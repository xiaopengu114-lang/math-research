"""Exact finite-model count for A356856 with N=22, Y=4000.

No floating-point arithmetic, matrix rank, external libraries or stored results.
The polynomial counts are obtained by fixing/scaling coordinates x_2 and x_3.
"""
from collections import defaultdict
from fractions import Fraction
from functools import cache
from math import isqrt, prod, gcd
import json
from pathlib import Path

N, Y = 22, 4000
R = (2, 3, 5, 7, 11, 13, 17, 19)


def primes(n):
    return [q for q in range(2, n + 1) if all(q % k for k in range(2, isqrt(q) + 1))]


def val(a, q):
    e = 0
    while a % q == 0:
        a //= q
        e += 1
    return e


A = tuple(a for a in range(2, N + 1) if gcd(*[val(a, r) for r in R]) == 1)
D = len(R)
V = tuple(tuple(val(a, r) for r in R) for a in A)
assert A == (2, 3, 5, 6, 7, 10, 11, 12, 13, 14, 15, 17, 18, 19, 20, 21, 22)


def mask_of(a):
    return 1 << A.index(a)


def selected(mask, a):
    return bool(mask & mask_of(a))


def cases(q=None):
    # Each entry is (x2, x3, multiplicity as factors q-k).
    # x2=0: x3=0 or x3 nonzero; x2!=0: scale x2 to 1.
    yield 0, 0, ()
    yield 0, 1, (1,)
    if q is not None:
        for t in range(q):
            yield 1, t, (1,)
    else:
        for t in (0, 1, 2, -1, -2, Fraction(-1, 2)):
            yield 1, t, (1,)
        # t outside the six exceptional values has the same equalities
        # as the representative 100 (used over Q, not modulo q).
        yield 1, 100, (1, 6)


def case_factors(mask, x, y, q=None):
    def reduce(v):
        return v if q is None else v % q

    for a, v in zip(A, V):
        if mask & mask_of(a) and not any(v[2:]) and reduce(v[0] * x + v[1] * y) == 0:
            return None
    forbidden = [set() for _ in R[2:]]
    for a, v in zip(A, V):
        if not mask & mask_of(a) or not any(v[2:]):
            continue
        # In this range each remaining variable occurs linearly, alone.
        assert sum(v[2:]) == 1
        j = v[2:].index(1)
        forbidden[j].add(reduce(-v[0] * x - v[1] * y))
    return tuple(len(s) for s in forbidden)


def mul_linear(poly, k):
    result = [0] * (len(poly) + 1)
    for i, coefficient in enumerate(poly):
        result[i] -= k * coefficient
        result[i + 1] += coefficient
    return result


def polynomial(mask):
    result = [0] * (D + 1)
    for x, y, multiplicity in cases():
        fs = case_factors(mask, x, y)
        if fs is not None:
            poly = [1]
            for k in fs + multiplicity:
                poly = mul_linear(poly, k)
            for i, c in enumerate(poly):
                result[i] += c
    return tuple(result)


def peval(poly, q):
    acc = 0
    for c in reversed(poly):
        acc = acc * q + c
    return acc


def count_small(mask, q):
    ans = 0
    for x, y, multiplicity in cases(q):
        fs = case_factors(mask, x, y, q)
        if fs is not None:
            ans += prod(q - k for k in fs + multiplicity)
    return ans


def sign_assignments():
    # Lists of (c, bits) for each jointly feasible subset of candidates.
    feasible = defaultdict(list)
    for c in (1, 3, 5, 7):
        for oddbits in range(1 << (D - 1)):
            bits = (int(c in (3, 5)),) + tuple((oddbits >> j) & 1 for j in range(D-1))
            full = sum(1 << j for j, v in enumerate(V) if sum(a*b for a,b in zip(v,bits)) % 2)
            mask = full
            while True:
                feasible[mask].append((c, bits))
                if mask == 0:
                    break
                mask = (mask-1) & full
    return feasible


@cache
def residue_counts(q, c, sign, exponent):
    # q=3 uses U mod 9 to allow the divisibility condition 9 | U-1.
    modulus = q ** (2 if q == 3 else 1)
    n0 = n1 = 0
    squares = {k*k % q for k in range(1, q)}
    for u in range(1, modulus):
        if u % q == 0 or (u-1) % (q ** exponent):
            continue
        bit = (int(u % q not in squares) + ((c-1)//2)*((q-1)//2)) % 2
        if bit == sign:
            if u % q == 1:
                n1 += 1
            else:
                n0 += 1
    return n0, n1


def local_weight(c, bits, m, fs):
    if (c-1) % (2 ** val(m, 2)):
        return 0
    ans = 1
    for j, q in enumerate(R[1:], 1):
        n0, n1 = residue_counts(q, c, bits[j], val(m, q))
        ans *= n0*q**D + n1*fs[q]
    return ans


def run():
    feasible = sign_assignments()
    assert len(feasible) == 30304  # 30303 nonempty subsets and the empty one
    outer = [q for q in primes(Y) if q not in R]
    outer_den = prod((q-1)*q**D for q in outer)
    local_den = 4 * prod((q-1)*q**(D + int(q == 3)) for q in R[1:])
    denom = outer_den * local_den

    # Aggregate signed small-prime numerators by F(q) polynomial for all
    # q outside R. The common denominator never needs fraction reduction.
    sums = defaultdict(lambda: [0, 0])
    for mask, sign_vectors in sorted(feasible.items()):
        poly = polynomial(mask)
        fs = {q: count_small(mask,q) if q < 7 else peval(poly,q) for q in R[1:]}
        assert all(0 <= n <= q**D for q,n in fs.items())
        assert peval(poly,7) == count_small(mask,7)
        assert peval(poly,11) == count_small(mask,11)
        e_sign = (-1) ** mask.bit_count()
        if mask:
            m = A[mask.bit_length()-1]
            sums[poly][0] -= e_sign * sum(local_weight(c, bits, m, fs) for c,bits in sign_vectors)
        sums[poly][1] += e_sign * sum(local_weight(c, bits, 1, fs) for c,bits in sign_vectors if c != 1)

    b_num = e_num = 0
    for poly, (b,e) in sorted(sums.items()):
        outer_num = prod((q-2)*q**D + peval(poly,q) for q in outer)
        b_num += b*outer_num
        e_num += e*outer_num

    # Exact inequalities. Display floors, never round by floating point.
    B, E = Fraction(b_num,denom), Fraction(e_num,denom)
    assert Fraction(54778886224329310719,10**20) < B < Fraction(54778886224329310720,10**20)
    assert Fraction(435054866196817700,10**20) < E < Fraction(435054866196817701,10**20)
    lower, upper = B-Fraction(1,Y), B+E+Fraction(1,Y)
    assert Fraction(54753886,10**8) < lower
    assert upper < Fraction(55238942,10**8)
    assert Fraction(543,1000) < lower < upper < Fraction(553,1000)

    def decimal_floor(x, digits=25):
        n = x.numerator * 10**digits // x.denominator
        return f'{n//10**digits}.{n%10**digits:0{digits}d}'

    print('A =', A)
    print('Feasible masks:', len(feasible), 'polynomials:', len(sums))
    print('B floor:', decimal_floor(B))
    print('E floor:', decimal_floor(E))
    print('B-1/Y floor:', decimal_floor(lower))
    print('B+E+1/Y floor:', decimal_floor(upper))
    print('PASS: all exact rational inequalities')
    # Data used by the independent Lean arithmetic check.
    data = {'N': N, 'Y': Y, 'dimension': D, 'outer': outer, 'local_den': local_den,
            'groups': [[list(p), b, e] for p,(b,e) in sorted(sums.items())]}
    Path(__file__).with_name('short_groups.json').write_text(json.dumps(data, indent=2), encoding='utf-8')


if __name__ == '__main__':
    run()

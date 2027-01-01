"""Reconstruct the stronger A356856 interval using sparse coordinates.

Every local count is integral. For the long Euler products we use integer
fixed-point lower bounds with a uniform, explicitly charged error. Singleton
prime coordinates are integrated by counting the selected singleton subsets
of each possible size with a generating polynomial.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import gcd, isqrt, prod
from pathlib import Path
import json
import argparse

Y = 100000
CORE = (2, 3, 5, 7, 11, 13)
SINGLE = (17, 19, 23, 29, 31, 37, 41, 43, 47)
R = CORE + SINGLE
D = len(R)
SCALE = 10**40


def val(a, q):
    e = 0
    while a % q == 0:
        a //= q
        e += 1
    return e


A = tuple(a for a in range(2,32) if gcd(*[val(a,r) for r in R]) == 1)
C = tuple(a for a in A if a not in SINGLE)
V = tuple(tuple(val(a,r) for r in CORE) for a in C)
assert len(A) == 24 and len(C) == 19


def primes(n):
    sieve = bytearray(b'\x01') * (n+1)
    sieve[:2] = b'\x00\x00'
    for q in range(2,isqrt(n)+1):
        if sieve[q]:
            sieve[q*q::q] = bytes((n-q*q)//q+1)
    return [q for q in range(2,n+1) if sieve[q]]


def mul_linear(poly, k):
    ans = [0]*(len(poly)+1)
    for j,c in enumerate(poly):
        ans[j] -= k*c
        ans[j+1] += c
    return ans


def poly_eval(p,q):
    n = 0
    for c in reversed(p):
        n = n*q+c
    return n


def prepare_cases(q=None):
    # In x2=1, only these seven x3 values affect the zero tests or
    # coincidences between forbidden values of a remaining coordinate.
    points = [(0,0,()), (0,1,(1,))]
    if q is None:
        points.extend((1,t,(1,)) for t in (0,1,2,-1,-2,-3,Fraction(-1,2)))
        points.append((1,100,(1,7)))
    else:
        points.extend((1,t,(1,)) for t in range(q))
    data = []
    for x,y,mult in points:
        zero_mask = 0
        collisions = [defaultdict(int) for _ in CORE[2:]]
        for j,v in enumerate(V):
            z = v[0]*x+v[1]*y
            if q is not None:
                z %= q
            if not any(v[2:]):
                if z == 0:
                    zero_mask |= 1 << j
            else:
                assert sum(v[2:]) == 1
                collisions[v[2:].index(1)][z] |= 1 << j
        data.append((zero_mask,tuple(tuple(d.values()) for d in collisions),mult))
    return data


CASES = prepare_cases()
SMALL_CASES = {q: prepare_cases(q) for q in (3,5,7)}


@cache
def factors_poly(factors):
    p = [1]
    for k in factors:
        p = mul_linear(p,k)
    return p


def core_count(mask, q=None):
    cases = CASES if q is None else SMALL_CASES[q]
    ans = [0]*7 if q is None else 0
    for zeros,groups,mult in cases:
        if mask & zeros:
            continue
        fs = tuple(sum(bool(mask & g) for g in gs) for gs in groups) + mult
        if q is None:
            for j,c in enumerate(factors_poly(tuple(sorted(fs)))):
                ans[j] += c
        else:
            ans += prod(q-k for k in fs)
    return tuple(ans) if q is None else ans


def sign_histograms():
    feasible = defaultdict(list)
    for c in (1,3,5,7):
        for s in range(32):
            bits = (int(c in (3,5)),) + tuple((s >> j)&1 for j in range(5))
            full = sum(1<<j for j,v in enumerate(V) if sum(x*y for x,y in zip(v,bits))%2)
            mask = full
            while True:
                feasible[mask].append((c,s))
                if mask == 0:
                    break
                mask = (mask-1)&full
    hist = defaultdict(Counter)
    for mask,signs in feasible.items():
        poly = core_count(mask)
        f3,f5,f7 = (core_count(mask,q) for q in (3,5,7))
        assert f7 == poly_eval(poly,7)
        key = (poly,f3,f5)
        m = C[mask.bit_length()-1] if mask else 0
        sg = (-1)**mask.bit_count()
        for c,s in signs:
            hist[key][m,c,s] += sg
    print('Core masks:',len(feasible),'count types:',len(hist),flush=True)
    return hist


@cache
def residue_counts(q,c,sign,exp):
    modulus = q**(1+int(q==3))
    squares = {x*x%q for x in range(1,q)}
    n0=n1=0
    for u in range(1,modulus):
        if u%q == 0 or (u-1)%q**exp:
            continue
        bit = (int(u%q not in squares) + ((c-1)//2)*((q-1)//2))%2
        if sign == bit:
            if u%q==1:
                n1+=1
            else:
                n0+=1
    return n0,n1


def local_factors(q,c,m,f):
    return tuple(n0*q**D+n1*f for n0,n1 in
                 (residue_counts(q,c,s,val(m,q)) for s in (0,1)))


def singleton_coeff(c,m,k,fs,mode):
    # [unselected, selected] local factors; coefficient at k enforces the
    # number of selected singleton primes. Mode B additionally enforces max S.
    coeff = [1]+[0]*k
    for q in SINGLE:
        pos,neg = local_factors(q,c,m,fs[q])
        free = pos+neg
        if mode == 'B':
            a,b = (free,neg) if q<m else ((0,neg) if q==m else (free,0))
        elif mode == 'extra':
            a,b = free,neg
        else:
            a,b = free,neg if q<=31 else 0
        coeff = [a*coeff[j] + (b*coeff[j-1] if j else 0) for j in range(k+1)]
    return coeff[k]


def weight(h,fs,c,m,k,mode):
    if not h or (c-1) % (2**val(m,2)):
        return 0
    sc = singleton_coeff(c,m,k,fs,mode)
    if not sc:
        return 0
    f = [local_factors(q,c,m,fs[q]) for q in CORE[1:]]
    return sc*sum(count*prod(pair[(s>>j)&1] for j,pair in enumerate(f))
                  for s,count in h.items() if count)


def outer_floor(poly,k,outer):
    # Fq as the proportion of q^D points surviving the local nonzero tests.
    n = SCALE
    for q,qD,qcore_factor in outer:
        f = poly_eval(poly,q)*qcore_factor[k]
        den = (q-1)*qD
        num = (q-2)*qD+f
        assert 0 <= num <= den
        n = n*num//den
    return n


def compute(resume=False):
    outer = [(q,q**D,tuple((q-1)**k*q**(len(SINGLE)-k) for k in range(10)))
             for q in primes(Y) if q not in R]
    local_den = 4*prod((q-1)*q**(D+int(q==3)) for q in R[1:])
    # B, E3, E5, E7(extra), E7(m) for the six divisibility conditions.
    conditions = [(3,1,'base'),(5,1,'base'),(7,1,'extra')]+[(7,m,'base') for m in (35,19,39,43,23,47)]
    checkpoint = Path(__file__).with_name('strong_checkpoint.json')
    state = json.loads(checkpoint.read_text()) if resume and checkpoint.exists() else None
    grouped = defaultdict(lambda: [0]*10)
    start = 0
    if state:
        start = state['types_done']
        for poly,k,cs in state['groups']:
            grouped[tuple(poly),k] = cs
    if state and state.get('aggregation_done'):
        hist = {}
    else:
        hist = sign_histograms()
    for index,((poly,f3,f5),h) in enumerate(hist.items(),1):
        if index <= start:
            continue
        by_max = defaultdict(Counter)
        all_by_c = defaultdict(Counter)
        for (m,c,s),v in h.items():
            if v:
                by_max[m,c][s] += v
                all_by_c[c][s] += v
        # Build the prefix distributions for B at each possible maximum.
        rows = []
        for c in (1,3,5,7):
            pref = Counter(by_max[0,c])
            for m in A:
                use = dict(pref) if m in SINGLE else dict(by_max[m,c])
                if use:
                    rows.append((c,m,use))
                pref.update(by_max[m,c])
        core_counts = {q: f3 if q==3 else f5 if q==5 else poly_eval(poly,q) for q in R[1:]}
        for k in range(10):
            fs = {q:n*(q-1)**k*q**(len(SINGLE)-k) for q,n in core_counts.items()}
            coeffs = [0]*10
            if k <= 5:
                coeffs[0] = -(-1)**k*sum(weight(hrow,fs,c,m,k,'B') for c,m,hrow in rows)
            for j,(c,m,mode) in enumerate(conditions,1):
                if k<=5 or mode=='extra':
                    coeffs[j] = (-1)**k*weight(all_by_c[c],fs,c,m,k,mode)
            if any(coeffs):
                for j,c in enumerate(coeffs):
                    grouped[poly,k][j] += c
        if index%25 == 0 or index==len(hist):
            state = {'types_done':index,'aggregation_done':index==len(hist),
                     'groups':[[list(p),k,cs] for (p,k),cs in grouped.items()]}
            checkpoint.write_text(json.dumps(state))
            print('Processed types',index,'/',len(hist),'product types',len(grouped),flush=True)

    total = state.get('total',[0]*10)
    errors = state.get('errors',[0]*10)
    product_start = state.get('products_done',0)
    items = [(p,k,cs) for (p,k),cs in grouped.items() if any(cs)]
    for products,(p,k,cs) in enumerate(items,1):
        if products <= product_start:
            continue
        v = outer_floor(p,k,outer)
        for j,c in enumerate(cs):
            total[j] += c*v
            errors[j] += abs(c)*len(outer)
        if products%50==0 or products==len(items):
            state.update(total=total,errors=errors,products_done=products)
            checkpoint.write_text(json.dumps(state))
            print('Euler products',products,'/',len(items),flush=True)
    # A single floor product differs from the exact value by at most
    # len(outer) / SCALE. These intervals include every error even for
    # negative inclusion-exclusion coefficients.
    denom = SCALE*local_den
    lows = [Fraction(v-e,denom) for v,e in zip(total,errors)]
    highs = [Fraction(v+e,denom) for v,e in zip(total,errors)]
    # The cloud's written estimate 1/Y gives the first-round bound. For
    # even Y, every prime q>Y is odd. Pair an odd n>Y with n-1, whose term
    # is larger, and telescope the complete sum from n=Y onwards. Thus
    # sum_{q>Y} 1/(q(q-1)) <= 1/(2(Y-1)).
    assert Y % 2 == 0 and Y > 2
    coarse_lower = lows[0]-Fraction(1,Y)
    coarse_upper = sum(highs)+Fraction(1,Y)
    tail_error = Fraction(1,2*(Y-1))
    lower = lows[0]-tail_error
    upper = sum(highs)+tail_error
    def floor(x,d=25):
        n=x.numerator*10**d//x.denominator
        return f'{n//10**d}.{n%10**d:0{d}d}'
    print('Euler products:',products)
    for j,(lo,hi) in enumerate(zip(lows,highs)):
        print(j,'interval floors',floor(lo),floor(hi))
    print('coarse density lower/upper floors:',floor(coarse_lower),floor(coarse_upper))
    print('sharpened density lower/upper floors:',floor(lower),floor(upper))
    assert Fraction(5484544,10**7) < coarse_upper < Fraction(5484545,10**7)
    assert Fraction(5480644,10**7) < lower and upper < Fraction(5484495,10**7)
    assert Fraction(5480594,10**7) < lower
    assert upper < Fraction(5484529,10**7)
    art = SCALE
    qs = primes(Y)
    for q in qs:
        d = q*(q-1)
        art = art*(d-1)//d
    art_lo = Fraction(art,SCALE)*(1-tail_error)
    art_hi = Fraction(art+len(qs),SCALE)
    rest_lo,rest_hi = lower-art_hi,upper-art_lo
    assert Fraction(372,1000) < art_lo < art_hi < Fraction(376,1000)
    assert Fraction(172,1000) < rest_lo < rest_hi < Fraction(176,1000)
    print('Artin constant bound floors:',floor(art_lo),floor(art_hi))
    print('R1 remainder bound floors:',floor(rest_lo),floor(rest_hi))
    print('PASS: exact strong interval 0.5480594 < delta < 0.5484529')


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--resume', action='store_true', help='reuse an intermediate checkpoint from this script')
    compute(parser.parse_args().resume)

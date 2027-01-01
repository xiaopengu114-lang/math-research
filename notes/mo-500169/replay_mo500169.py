"""Independent arithmetic and symbolic checks for the MO500169 audit.

Run with Python 3 and SymPy. Finite checks do not prove the classifications.
Uses no network or random sampling. Exceptions cause a nonzero exit.
"""
from collections import Counter
from math import comb


def primes(limit):
    return [p for p in range(3, limit + 1, 2)
            if all(p % d for d in range(3, int(p**0.5) + 1, 2))]


def hasse_coefficients(p):
    m = (p - 1) // 2
    return [comb(m, k)**2 % p for k in range(m + 1)]


def evaluate(coeffs, x, p):
    value = 0
    for coefficient in reversed(coeffs):
        value = (value * x + coefficient) % p
    return value


def power_sum_checks():
    counts = Counter()
    for p in primes(401):
        h = hasse_coefficients(p)
        values = [evaluate(h, x, p) for x in range(p)]
        s = 1 if p % 4 == 1 else -1
        squares = {x*x % p for x in range(1, p)}
        chi = [0] + [1 if x in squares else -1 for x in range(1, p)]
        for t in range(p):
            trace = -sum(chi[x*(x-1)*(x-t) % p] for x in range(p))
            assert (values[t] - s*trace) % p == 0, (p, t, trace)
            assert values[t] == s*values[(1-t) % p] % p
            if t == 0:
                assert trace == s
            elif t == 1:
                assert trace == 1
            else:
                assert trace*trace <= 4*p
            counts['trace and reflection'] += 1
        for u in range(p):
            pairs = [(u*u, 4*u, (1+u)**2, 1, 'degree 2'),
                     (1+2*u, (1+2*u)**3, (1-u)**3*(1+u),
                      (1-u)*(1+u)**3, 'degree 3'),
                     (u**4, 8*u*(1+u*u), (1+u)**4, 1, 'degree 4')]
            for left_num, right_num, right_den, left_den, label in pairs:
                if left_den % p == 0 or right_den % p == 0:
                    continue
                left = left_num * pow(left_den, -1, p) % p
                right = right_num * pow(right_den, -1, p) % p
                assert values[left] == values[right], (label, p, u, left, right)
                counts[label] += 1
                if left in (0, 1) or right in (0, 1):
                    counts[label + ' singular'] += 1
    print('Trace, reflection, and isogeny formula checks:', dict(counts))


def rank_mod_p(rows, p):
    if not rows:
        return 0
    rank = 0
    for col in range(len(rows[0])):
        pivot = next((j for j in range(rank, len(rows)) if rows[j][col] % p), None)
        if pivot is None:
            continue
        rows[rank], rows[pivot] = rows[pivot], rows[rank]
        inv = pow(rows[rank][col], -1, p)
        rows[rank] = [x*inv % p for x in rows[rank]]
        for j in range(rank+1, len(rows)):
            scale = rows[j][col]
            if scale:
                rows[j] = [(x-scale*y) % p for x, y in zip(rows[j], rows[rank])]
        rank += 1
    return rank


def rank_checks():
    counts = Counter()
    for p in primes(500):
        if p < 53:
            continue
        roots = [a for a in range(p) if (a**3-2) % p == 0]
        if roots:
            counts['rational primes'] += 1
        for a in roots:
            h = hasse_coefficients(p)
            hv = [evaluate(h, x, p) for x in range(p)]
            rows = []
            for x in range(p):
                qs = [x, x*x+x+a, x**3+a*x+1, x**4+a*x*x+3]
                qs = [q % p for q in qs]
                if any(q in (0, 1) for q in qs):
                    continue
                columns = [1] + [hv[q] for q in qs]
                rows.append([v*x**k % p for v in columns for k in range(3)])
            assert rank_mod_p(rows, p) == 15, (p, a)
            counts['degree-one reductions'] += 1
    print('Cubic-field rank checks (every root, 15 columns):', dict(counts))


def trim(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def add(a, b, p):
    out = [0] * max(len(a),len(b))
    for i, x in enumerate(a):
        out[i] = x
    for i, x in enumerate(b):
        out[i] = (out[i]+x) % p
    return trim(out)


def scale(a, n, p):
    return trim([x*n % p for x in a])


def mul(a, b, p):
    if not a or not b:
        return []
    out = [0] * (len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] = (out[i+j]+x*y) % p
    return trim(out)


def derivative(a, p):
    return trim([i*a[i] % p for i in range(1, len(a))])


def powers(a, n, p):
    out = [[1]]
    for _ in range(n):
        out.append(mul(out[-1], a, p))
    return out


def pf_operator(n, m, p):
    """Polynomial coefficients of the Picard–Fuchs pullback by n/m."""
    u = add(mul(derivative(n,p),m,p), scale(mul(n,derivative(m,p),p),-1,p),p)
    v = add(mul(derivative(u,p),m,p), scale(mul(u,derivative(m,p),p),-2,p),p)
    a = mul(n,add(m,scale(n,-1,p),p),p)
    a2 = mul(mul(a,u,p),mul(m,m,p),p)
    a1 = mul(add(mul(add(m,scale(n,-2,p),p),mul(u,u,p),p),
                 scale(mul(a,v,p),-1,p),p),m,p)
    a0 = scale(mul(mul(u,u,p),u,p),-pow(4,-1,p),p)
    return a0,a1,a2


def apply_pf(operator, f, p):
    f1 = derivative(f,p)
    f2 = derivative(f1,p)
    return add(add(mul(operator[0],f,p),mul(operator[1],f1,p),p),
               mul(operator[2],f2,p),p)


def block_checks():
    total = 0
    blocks = 0
    nonzero_boundary = 0
    for p in primes(151):
        if p < 17:
            continue
        coeffs = hasse_coefficients(p)
        for n,m in [([2,1,1,1],[1,1]), ([1,0,2,0,1],[1,1,1]),
                    ([1,0,0,0,0,1],[1]), ([1,2,0,1],[1,0,1])]:
            # F=M^p H_p(N/M), formed independently by exact polynomial products.
            npowers = powers(n,len(coeffs)-1,p)
            mpowers = powers(m,p,p)
            f = []
            for k,c in enumerate(coeffs):
                f = add(f,scale(mul(npowers[k],mpowers[p-k],p),c,p),p)
            operator = pf_operator(n,m,p)
            assert not apply_pf(operator,f,p), (p,n,m)
            e = max(len(a)-1 for a in operator)
            folded = []
            for k in range(0,len(f),p):
                block = f[k:k+p]
                residual = apply_pf(operator,block,p)
                assert all(i < e or i >= p for i,c in enumerate(residual) if c), (p,n,m,k)
                assert len(residual) <= p+e
                blocks += 1
                nonzero_boundary += bool(residual)
                folded = add(folded,[0]*(k//p)+block,p)
            for x in range(p):
                den = evaluate(m,x,p)
                assert evaluate(folded,x,p) == evaluate(f,x,p)
                if den:
                    q = evaluate(n,x,p)*pow(den,-1,p) % p
                    assert evaluate(folded,x,p) == den*evaluate(coeffs,q,p)%p
            total += 1
    print('Picard-Fuchs denominator clearing and block folding:', total,
          'cases,', blocks, 'blocks,', nonzero_boundary, 'nonzero boundary residuals')


def symbolic_checks():
    import sympy as sp
    u, e = sp.symbols('u e')
    r = 1/(1-u*u)
    L = (1+2*u)/((1-u)*(1+u)**3)
    M = (1+2*u)**3/((1-u)**3*(1+u))
    assert sp.cancel(3*r**4 - 4*(1+L)*r**3 + 6*L*r*r - L*L) == 0
    f = e*(e-1)*(e-L)
    X = lambda z: 3*z + 2*sp.diff(f,e).subs(e,z)/(r-z) - 2*r
    assert sp.cancel(X(1)-X(0)-((1-u)/(1+u))**2) == 0
    assert sp.cancel((X(L)-X(0))/(X(1)-X(0))-M) == 0
    land = lambda z: 4*z/(1+z)**2
    assert sp.cancel(land(2*u/(1+u*u))-8*u*(1+u*u)/(1+u)**4) == 0
    print('Symbolic division-polynomial, Velu scaling, and degree-4 composition: PASS')

    # Exact left Ore remainder for D^r x^k modulo R L_j, j=0,1, k=0,1.
    # L_j = D^2 + a_j D + b_j. Test the isotypic-projector construction
    # with q=x and q=x+2 (different singular loci). This is an example only.
    x = sp.symbols('x')
    qs = [x,x+2]
    ops = [((1-2*q)/(q*(1-q)), -1/(4*q*(1-q))) for q in qs]
    pairs = [(x**k,sp.S.Zero) for j in range(2) for k in range(2)]
    cols = []
    for _ in range(8):
        cols.append(sp.Matrix([v for pair in pairs for v in pair]))
        new = []
        for index, (v,w) in enumerate(pairs):
            a,b = ops[index//2]
            new.append((sp.cancel(sp.diff(v,x)-w*b),
                        sp.cancel(v+sp.diff(w,x)-w*a)))
        pairs = new
    mat = sp.Matrix.hstack(*cols)
    rhs = sp.Matrix([1,0,x,0,0,0,0,0])
    from sympy.polys.matrices import DomainMatrix
    dm = DomainMatrix.from_Matrix(mat).to_field()
    dr = DomainMatrix.from_Matrix(rhs).convert_to(dm.domain)
    num,den = dm.solve_den(dr)
    result = num.to_Matrix() / dm.domain.to_sympy(den)
    assert all(sp.cancel(term)==0 for term in mat*result-rhs)
    other = sp.eye(8)[:,0] - result
    assert all(sp.cancel(term)==0 for term in mat*other-(cols[0]-rhs))
    print('Exact Ore projector example: two operators, k=0,1, order <= 7: PASS')


if __name__ == '__main__':
    power_sum_checks()
    rank_checks()
    block_checks()
    symbolic_checks()
    print('ALL CHECKS PASSED')

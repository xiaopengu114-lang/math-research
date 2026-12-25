"""Rational interval checks and an independent, exhaustive second verification."""
from fractions import Fraction as F
from itertools import count

def log_bounds(x):
    r = F(x-1, x+1)
    s = 2*sum(r**j / j for j in range(1, 40, 2))
    return s, s+2*r**41/(41*(1-r*r))

assert F('.69') < log_bounds(2)[0] < log_bounds(2)[1] < F('.694')
assert log_bounds(3)[1] < F('1.1')
g = F('.10009')
assert F('.10729') + F(5,12) < F(13,24)
assert F(5,18)*F(5,4) + F(3,2)/9 == F(37,72)
for lam,bits in [(F(5,36),75),(F(37,72),110)]:
    h = (g*F(8,235) + F('.368') + (F(1,4)+lam)*F('1.1') - F('.31891')
         + F(13,24)*F('.694'))/(g-F(1,12))
    assert h < F('.69')*bits
    print("height bound",h,"<",bits,"log(2)")

# Recheck each family with a different search method.
# Odd prime exponents and exponent 4 suffice by divisibility.
# Use a modular sieve per exponent, then exact Newton iteration.
def prime(k):
    return k>=2 and all(k%i for i in range(2,k) if i*i<=k)

def root(n,q):
    x = 1 << ((n.bit_length()+q-1)//q)
    while True:
        t = ((q-1)*x + n//x**(q-1))//q
        if t>=x:
            assert x**q <= n < (x+1)**q
            return x
        x = t

def check(bits, ds):
    bound = 2**bits
    # For each difference, any match forces one residue simultaneously
    # at every modulus used in the test for q.
    src = []
    for p in range(5, bits):
        for m in range(3,root(bound-1,p)+1,2):
            u = pow(m,p)
            src.append(u)
    nq = nr = 0
    # Use the smaller base range when both exponents are large.
    # Sweep q-th powers directly if q>=7, looking for a p-th power.
    high = set()
    for q in range(7,bits):
        if prime(q):
            for y in range(2,root(bound-1,q)+1):
                high.add(y**q)
    checks = []
    for q in (3,4,5):
        prime_list = []
        for k in count(1):
            r = k*q+1
            if prime(r):
                prime_list.append((r,frozenset(pow(i,q,r) for i in range(r))))
                if len(prime_list)==7:
                    break
        checks.append((q,prime_list))
    for u in src:
        for d in ds:
            z = u+d if d else (u-1)//2
            if not 2<=z<bound:
                continue
            nq+=1
            assert z not in high
            for q, filters in checks:
                for r,S in filters:
                    if z%r not in S:
                        break
                else:
                    nr+=1
                    assert root(z,q)**q != z
    print(bits,len(src),nq,"passed,",nr,"exact roots after sieving")

if not __debug__:
    raise SystemExit("Please use Python without -O")
check(75,[0,2,-2,4,-4,8,-8])
check(110,[6,-6])

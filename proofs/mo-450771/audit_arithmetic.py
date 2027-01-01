"""Independent integer scans and exact rational log comparisons for MO450771."""
from fractions import Fraction as Q
from functools import lru_cache
from math import factorial, isqrt
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
SCALE = 10**12
E = [736,472,400,328,270,230,199,173,154,138]
G = Q(69,1000)
B = Q(4001,3000)

def primes(start, count):
    out = []
    for x in range(start, start+10000):
        if x >= 2 and all(x%d for d in range(2,isqrt(x)+1)):
            out.append(x)
            if len(out) == count:
                return out
    raise ValueError('prime range exhausted')

def sieve(limit, qs):
    remaining = list(range(limit))
    for q in qs:
        squares = bytearray(q)
        for a in range(q//2+1):
            squares[a*a%q] = 1
        next_remaining, f, prev = [], 1, 0
        for n in remaining:
            for i in range(prev+1,n+1):
                f = f*i%q
            if squares[(8*f+9)%q]:
                next_remaining.append(n)
            prev = n
        remaining = next_remaining
        if remaining == [2]:
            break
    assert remaining == [2], remaining
    print('triangle',limit,remaining,'last modulus',q,flush=True)

def log_series(y):
    """Exact rational lower and upper bounds for log(y), 1 <= y <= 2."""
    t = (y-1)/(y+1)
    t2 = t*t
    partial, power = Q(0), t
    for j in range(24):
        partial += 2*power/(2*j+1)
        power *= t2
    return partial, partial+2*power/(49*(1-t2))

LOG2 = log_series(Q(2))

@lru_cache(None)
def log_interval(n):
    shift = n.bit_length()-1
    lo,hi = log_series(Q(n,2**shift))
    lo += shift*LOG2[0]
    hi += shift*LOG2[1]
    return (lo*SCALE).__floor__(), (hi*SCALE).__ceil__()

def lower(n):
    return Q(log_interval(n)[0],SCALE)

def upper(n):
    return Q(log_interval(n)[1],SCALE)

def C():
    return 20+Q(2,3)*upper(2)-G*lower(8)

def polygon_height_bounds():
    # W_E(M n! / h²) <= F_E(n) + .736 log(r-2) + .336 log h.
    e = [0]+E+[138,138]
    assert max(e[k-2]-e[k] for k in range(2,len(e))) == 336
    assert Q(336,1000)+2*G-Q(2,3) < 0
    assert Q(736,1000)+Q(2,3)-G == B
    cs = [970,960,960,945,945,945,945,930,930]
    usmall = Q(E[0],1000)-sum(Q((E[j-2]-E[j-1])*c,10**6*j) for j,c in enumerate(cs,2))
    ubig = Q(101624,100000)*Q(E[0],1000)-sum(Q((E[j-2]-E[j-1])*980,10**6*j) for j in range(2,11))
    # Rosser-Schoenfeld theta lower-bound thresholds, as quoted by Hotta.
    thresholds = {970:3457,960:1481,945:853,930:599,980:7481}
    assert all(Q(7500,j)>=thresholds[c] for j,c in enumerate(cs,2))
    assert Q(10**8,10)>=thresholds[980]
    assert usmall < ubig < Q(548370,10**6)
    ps = [p for p in range(2,7500) if all(p%d for d in range(2,isqrt(p)+1))]
    margin = None
    for n in range(7000,7500):
        weighted = Q(sum(E[min(n//p,10)-1]*log_interval(p)[1] for p in ps if p<=n),1000*SCALE)
        m = G*n*(lower(n)-1)-weighted-2*B*upper(n)-C()
        assert m > 0,(n,m)
        margin = m if margin is None else min(margin,m)
    print('polygon cutoff direct comparison 7000..7499: minimum margin >',float(margin),flush=True)
    for n,u in [(7500,usmall),(10**8,ubig)]:
        m = n*(G*(lower(n)-1)-u)-2*B*upper(n)-C()
        derivative = G*lower(n)-u-2*B/n
        assert m>0 and derivative>0
        print('polygon cutoff monotone from', n,'margin >',float(m),'derivative >',float(derivative),flush=True)
    n=10000
    c=G*(lower(n)-1)-ubig
    assert c>0 and n*c-2*B*upper(n)-C()>0 and c-2*B/n>0
    print('large-r growth coefficient',str(G/B),'positive margin at 10000',float(n*c-2*B*upper(n)-C()),flush=True)
    # Unbalanced discriminant branch: r > (8/3)n!. For n >= 7000,
    # n(log n-1) > 2 log n + (G/B)n max(0,log(n/10000)).
    assert G/B < Q(1,10)
    assert (Q(9,10)-Q(2,7000))*lower(7000)>1

def polygon_candidates():
    data = (ROOT/'polygon_scan.txt').read_text(encoding='utf8')
    pairs = [(int(n),int(r)) for n,r in re.findall(r'^candidate (\d+) (\d+)$',data,re.M)]
    expected_count = sum(n*n-2 for n in range(2,7000))
    assert f'pairs {expected_count}, candidates {len(pairs)}' in data
    assert len(set(pairs)) == len(pairs)
    exact = []
    valid = []
    for n,r in pairs:
        assert 2<=n<7000 and 3<=r<=n*n
        d=r*r+8*(r-2)*factorial(n)
        s=isqrt(d)
        if s*s != d:
            continue
        j=Q(r-4+s,2*(r-2))
        exact.append((n,r,str(j)))
        if j.denominator==1:
            assert ((r-2)*j*j-(r-4)*j)/2 == factorial(n)+1
            valid.append((n,r,int(j)))
    assert len(exact)==13
    assert valid==[(2,3,2),(3,7,2),(4,4,5),(5,4,11),(6,36,7),(7,4,71),(8,24,61)]
    print('polygon paired scan',expected_count,'modular survivors',len(pairs))
    print('exact square discriminants',exact)
    print('solutions',valid)

if __name__=='__main__':
    sieve(8000,[8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123])
    sieve(1000000,primes(1000001,24))
    polygon_height_bounds()
    polygon_candidates()

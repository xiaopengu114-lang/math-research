"""MO 236296 for 0 <= variance / drift^2 <= 3/2.
Independent verifier using only the Python 3.10+ standard library.
All arithmetic in the proof is integer or rational. Run without -O.
"""
import argparse
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import isqrt, lcm

if not __debug__:
    raise RuntimeError("Do not disable assertions.")

D = 10**7
N = 128
T = 1024
HALF = F(1,2)
LIMIT = 99*D//100
EDGES = (F(0),HALF,F(1),F(6,5),F(27,20),F(57,40),F(59,40),F(3,2))
POINTS = [F(i,N) for i in range(N+1)]
SIGNS = (1,-1)

def ceil(x):
    return -(-x.numerator//x.denominator)

def upper(a,b):
    return -(-a//b)

def root(x, high=True):
    return F(isqrt((x.numerator*D*D)//x.denominator) + int(high), D)

def nodes(b, plus):
    # The mesh of possible distances before the penultimate step.
    a = 1-(root(1+b)-1)/2
    if plus:
        ys = (F(0),a,2-a,F(2),1+root(4-b,False))
        vals = [F(1)]+[root((y-1)**2+b) for y in ys[1:-1]]+[F(2)]
    else:
        ys = sorted({F(0),a,2-a,1-b/8,1+b/8,F(2)})
        vals = [max(0,(u+2-root((u-2)**2+b))/2) for u in map(lambda y:abs(y-1),ys)]
    assert list(ys)==sorted(ys)
    return ys,vals,a

def det(A):
    if len(A)==1:
        return A[0][0]
    return sum((-1)**k*a*det([row[:k]+row[k+1:] for row in A[1:]])
               for k,a in enumerate(A[0]) if a)

def profiles(ys, q):
    # Variables: two masses per node, then two first moments at infinity.
    total = [1,1]*len(ys)+[0,0]
    height = [y for y in ys for _ in SIGNS]+[F(1),F(1)]
    mean = [h*SIGNS[k%2] for k,h in enumerate(height)]
    cuts = sorted({s*(q-k) for s in SIGNS for k in range(int(2*q)+1)})
    def dot(v,x):
        return sum(a*b for a,b in zip(v,x))
    def solve(rows, rhs):
        for supp in combinations(range(len(total)),len(rows)):
            A = [[row[k] for k in supp] for row in rows]
            d = det(A)
            if d:
                x = [F(0)]*len(total)
                for j,k in enumerate(supp):
                    aj = [row[:j]+[v]+row[j+1:] for row,v in zip(A,rhs)]
                    x[k] = F(det(aj),d)
                if min(x)>=0 and dot(height,x)<=q:
                    yield tuple(x)
    points = set()
    for h_active in (False,True):
        rows = [total,height] if h_active else [total]
        rhs = [F(1),q] if h_active else [F(1)]
        for x in solve(rows,rhs):
            m = dot(mean,x)
            for d in (F(-1),F(0),F(1)):
                if abs(m+d)<=q:
                    points.add((x,d,m+d))
            # Free d forces a cut on m+d and an uncut extremal x.
            for t in cuts:
                if abs(t-m)<=1:
                    points.add((x,t-m,t))
        # When d is an endpoint the height, total mass and signed
        # moment constraints can all be active.
        for d in (F(-1),F(0),F(1)):
            for t in cuts:
                if abs(t-d)<=q:
                    for x in solve(rows+[mean],rhs+[t-d]):
                        points.add((x,d,t))
    return sorted(points)

def quadratic_data(ys, b):
    K = 1+ceil(2*(1+b))
    def L(k,t):
        if 2*(1-t)<=(k+b)*t:
            return t*(1-t)*b/(k+b)
        w = 1-(k+1)*t
        return t*(w+root(w*w+k*b*t*t))/2
    history = [[ceil(D*L(k,t)) for t in POINTS] for k in range(1,K+1)]
    recent = [[[ceil(D*t*max(0,1-(1+h)*t)) for t in POINTS]
               for h in heights] for heights in
              ([max(0,2-y) for y in ys],[min(y,2) for y in ys])]
    return history,recent

def base_rows(b, plus, ys, vals, a, profile, history, recent, o):
    q = 1+b
    x,d,m1 = profile
    j = 1-o
    prob = [x[i:-2:2] for i in range(2)]
    E = sum((prob[0][k]+prob[1][k])*v for k,v in enumerate(vals))
    L = sum(prob[j][k]*max(0,min(2,y)-2+a) + prob[o][k]*max(0,a-y)
            for k,y in enumerate(ys))
    bonus = (1-a)*(prob[o][0]/8+prob[j][0]/2) if plus else 0
    def arm(i):
        sign = SIGNS[i]
        c = [max(0,sign*d)]
        for k in range(len(history)-1):
            u = min(1,max(0,q-sign*m1-k))
            c.append(u + (min(0,sign*d) if k==0 else 0))
        assert 0<=min(c) and max(c)<=1
        vals = []
        for inward in range(2):
            if inward:
                gamma = L if i==j else E-L+bonus
            else:
                gamma = 2-E if i==0 else F(0)
            assert -1 <= gamma <= 3
            # Form each dot product over one common integer denominator.
            a0 = gamma-HALF
            weights = [F(w,2) for w in c]+list(prob[i])+[a0]
            payload = history+recent[inward]+[[k*(N-k)*D for k in range(N+1)]]
            weights[-1] /= N*N
            den = lcm(*(u.denominator for u in weights))
            terms = [(int(u*den),row) for u,row in zip(weights,payload,strict=True) if u]
            vals.append([upper(sum(num*row[k] for num,row in terms),den)
                         for k in range(N+1)])
        return vals
    return arm(0),arm(1)

@lru_cache(maxsize=1000)
def kernel(b, lo, beta):
    z = HALF+(HALF-lo)*b
    return [ceil(D*(1-beta)*((1+(z-1)*t)**2-max(0,(1+z)*t-1)**2)/4)
            for t in POINTS]

ABSCISSA = [s*j for s in SIGNS for j in range(N+1)]

@lru_cache(maxsize=None)
def denominators(u):
    assert 2*abs(u)<=T
    return [(T*N+u*j)**2 for j in ABSCISSA]

def best_shift(base, a, b, lo, beta, i):
    kern = [kernel(b,lo[i],beta), kernel(b,lo[1-i],F(0))]
    margin = upper(6*D,N*N)
    y = [max(0,g+h+margin) for r in range(2) for g,h in zip(base[r],kern[r])]
    def at(u):
        k, den, idx = 0, 1, 0
        for j,(g,d) in enumerate(zip(y,denominators(u))):
            if g*den > k*d:
                k,den,idx = g,d,j
        # Use the exact largest ratio as the quadratic coefficient.
        score = F(k*(T*N)**2,den)
        if u:
            score *= 1+F(u*u,T*T)/a
        return score,ABSCISSA[idx]
    value, idx = at(0)
    if a:
        u, h = 0, T//4
        while h:
            direction = a.numerator*idx*T-a.denominator*u*N
            if not direction:
                break
            u += h if direction>0 else -h
            cost, idx = at(u)
            value = min(value,cost)
            h //= 2
    return value

def run(a,b):
    count = peak = vertices = leaves = 0
    opts = (F(0),HALF,F(1),-HALF,F(1,4),F(3,4),F(-1,4),F(-1))
    for plus in (True,False):
        ys,vals,x = nodes(b,plus)
        hist,recent = quadratic_data(ys,b)
        profile = profiles(ys,1+b)
        assert profile
        vertices += len(profile)
        for o in range(2):
            for row in profile:
                base = base_rows(b,plus,ys,vals,x,row,hist,recent,o)
                @lru_cache(None)
                def cost(lo,beta,i):
                    nonlocal count
                    count += 1
                    return best_shift(base[i],a,b,lo,beta,i)
                def check(lo,hi,depth):
                    nonlocal peak,leaves
                    best = [10*D,10*D]
                    for beta in opts[:1] if not depth else opts[:3] if depth<3 else opts:
                        for i in range(2):
                            if beta and lo[i]==0 and hi[i]==HALF:
                                continue
                            if beta<0 and lo[i]==0:
                                continue
                            budget = beta*(lo[i] if beta<0 else hi[i])/2
                            best[i] = min(best[i],cost(lo,beta,i)+budget*D)
                        if sum(best)<=LIMIT:
                            peak = max(peak,ceil(sum(best)))
                            leaves += 1
                            return
                    if depth>=14:
                        raise ValueError((a,b,plus,o,row,lo,hi,best))
                    i = 0 if hi[0]-lo[0] >= (hi[1]-lo[1])/8 else 1
                    left, right = list(lo),list(hi)
                    left[i] = right[i] = (lo[i]+hi[i])/2
                    check(lo,tuple(right),depth+1)
                    check(tuple(left),hi,depth+1)
                check((F(0),F(0)),(HALF,HALF),0)
    print(a,b,vertices,leaves,count,peak,flush=True)
    return peak

def main():
    cmd = argparse.ArgumentParser(description=__doc__)
    cmd.add_argument('--band', type=int, choices=range(len(EDGES)-1))
    i = cmd.parse_args().band
    jobs = range(len(EDGES)-1) if i is None else [i]
    print('left right profiles leaves shift_searches upper_x_1e7',flush=True)
    peak = max(run(EDGES[j],EDGES[j+1]) for j in jobs)
    assert peak<=LIMIT
    print('verified',list(jobs),'upper x 10^7',peak)

if __name__=='__main__':
    main()

"""Alternative low-band geometry and primitive grid checks (stdlib only).

Run from the folder containing certificate/. This complements the full
verify_low_exact.py run. It does not perform the budget searches.
"""
from fractions import Fraction as F
from itertools import combinations,product
from math import floor,ceil
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
sys.path.insert(0,str(Path.cwd()/"certificate"))
import verify_low_exact as low

def solve(rows):
    # Gauss-Jordan on an augmented matrix of size <=4.
    n=len(rows)
    M=[list(map(F,r)) for r in rows]
    for j in range(n):
        k=next((k for k in range(j,n) if M[k][j]),None)
        if k is None:
            return
        M[j],M[k]=M[k],M[j]
        M[j]=[z/M[j][j] for z in M[j]]
        for k in range(n):
            if k!=j and M[k][j]:
                c=M[k][j]
                M[k]=[z-c*u for z,u in zip(M[k],M[j])]
    return tuple(r[-1] for r in M)

def enumerate_vertices(ys,q):
    # Unknowns are the nonzero masses/moments and the old mean t=m+d.
    # Besides mass=1, each family of parallel cutting planes contributes
    # at most one independent equation. This lists all basic points, with
    # no separate cases based on the activity of d.
    signs=(1,-1)*(len(ys)+1)
    h=tuple(y for y in ys for _ in range(2))+(F(1),F(1))
    total=len(h)
    cuts={sgn*(q-j) for sgn in (1,-1) for j in range(floor(2*q)+1)}
    pts=set()
    for n in (1,2,3):
        for support in combinations(range(total),n):
            mass=tuple(int(i<total-2) for i in support)+(0,1)
            if not any(mass[:-2]):
                continue
            height=tuple(h[i] for i in support)
            mean=tuple(h[i]*signs[i] for i in support)
            families=[
                [height+(0,q)],
                [tuple(-a for a in mean)+(1,d) for d in (-1,0,1)],
                [(0,)*n+(1,t) for t in cuts]
            ]
            for selected in combinations(families,n):
                for eq in product(*selected):
                    z=solve([mass,*eq])
                    if z is None or min(z[:-1])<=0:
                        continue
                    t=z[-1]
                    signed=sum(v*w for v,w in zip(mean,z))
                    d=t-signed
                    if abs(t)>q or abs(d)>1 or sum(v*w for v,w in zip(height,z))>q:
                        continue
                    point=[F(0)]*total
                    for k,value in zip(support,z):
                        point[k]=value
                    pts.add((tuple(point),d,t))
    return pts

def data(b,positive):
    D,N=low.D,low.N
    eps=F(1,D)
    y,v,a=low.nodes(b,positive)
    root=3-2*a
    assert (root-eps)**2<=1+b<root**2
    if positive:
        assert tuple(y[:-1])==(0,a,2-a,2)
        assert (y[-1]-1)**2<=4-b<(y[-1]-1+eps)**2
        assert (v[0],v[-1])==(1,2)
        for x,w in zip(y[1:-1],v[1:-1]):
            assert (w-eps)**2<=(x-1)**2+b<w**2
    else:
        assert set(y)=={0,a,2-a,2,1-b/8,1+b/8}
        for x,w in zip(y,v):
            u=abs(x-1)
            if w:
                root=u+2-2*w
                assert (root-eps)**2<=(u-2)**2+b<root**2
            else:
                assert (u+2-eps)**2<=(u-2)**2+b
    hist,recent=low.quadratic_data(y,b)
    assert len(hist)==1+ceil(2*(1+b))
    checks=0
    for k in range(N+1):
        t=F(k,N)
        for j,row in enumerate(hist,start=1):
            z=F(row[k],D)
            if not t:
                assert z==0
            elif 2*(1/t-1)<=j+b:
                assert 0<=z-t*t*(1/t-1)*b/(j+b)<eps
            else:
                # Isolate the square root, then square exactly.
                c=1/t-1-j
                trial=2*z/t**2-c
                assert trial>=0 and trial**2>=c*c+j*b
            checks+=1
        for inward,rows in enumerate(recent):
            for x,row in zip(y,rows,strict=True):
                h=min(2,x) if inward else 2-min(2,x)
                target=t*t*max(0,1/t-1-h) if t else 0
                assert 0<=F(row[k],D)-target<eps
                checks+=1
    return y,checks

def main():
    total=grids=0
    assert low.EDGES==(F(0),F(1,2),F(1),F(6,5),F(27,20),F(57,40),F(59,40),F(3,2))
    for b in low.EDGES[1:]:
        n=0
        for positive in (True,False):
            ys,checks=data(b,positive)
            got=enumerate_vertices(ys,1+b)
            expected=set(low.profiles(ys,1+b))
            assert got==expected,(b,positive,len(got-expected),len(expected-got))
            n+=len(got)
            grids+=checks
        total+=n
        print("upper",b,"profiles",n,flush=True)
    print("PASS",total,"profiles",grids,"grid primitive checks")

if __name__=="__main__":
    main()

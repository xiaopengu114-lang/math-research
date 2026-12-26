"""Independent mathematical spot checks for the MO236296 analytical audit.

Usage: python -B crosscheck.py path/to/certificate
Python >= 3.10, standard library, assertions enabled. No files are changed.
Use only the distributed scripts and data. They are imported for comparison.
This diagnostic does not replace either of the two full proof computations.
"""

import bisect
from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations, product
from math import ceil, floor, isqrt
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable Python assertions")
if len(sys.argv) != 2:
    raise SystemExit("usage: python -B crosscheck.py path/to/certificate")
sys.dont_write_bytecode = True
sys.path.insert(0,str(Path(sys.argv[1]).resolve()))
import verify_low_exact as low
import verify_rational as high


def solve(A,b):
    n = len(A)
    a = [[Q(x) for x in row]+[Q(r)] for row,r in zip(A,b,strict=True)]
    for k in range(n):
        pivot = next((j for j in range(k,n) if a[j][k]),None)
        if pivot is None:
            return None
        a[k],a[pivot] = a[pivot],a[k]
        d = a[k][k]
        a[k] = [x/d for x in a[k]]
        for j in range(n):
            if j != k and a[j][k]:
                d = a[j][k]
                a[j] = [x-d*y for x,y in zip(a[j],a[k],strict=True)]
    return [row[-1] for row in a]


def vertices(nodes,Qmax):
    # Treat d as a free signed variable. Enumerate all independent sets of
    # active rows on a fixed positive support. The constraints are mass,
    # height, d, and the signed-mean cut. Both infinity columns have mass 0.
    n=2*(len(nodes)+1)
    h=[v for v in list(nodes)+[Q(1)] for _ in (1,-1)]
    mass=[1]*(n-2)+[0,0]
    mean=[v*(-1)**i for i,v in enumerate(h)]
    cuts=sorted({sg*(Qmax-k) for k in range(floor(2*Qmax)+1)
                 for sg in (-1,1)})
    result=set()
    for height,endpoint,cut in product((0,1),repeat=3):
        count=height+endpoint+cut
        if not count:
            continue
        for I in combinations(range(n),count):
            if all(mass[j]==0 for j in I):
                continue
            rows=[[mass[j] for j in I]+[0]]
            rhs=[[1]]
            if height:
                rows.append([h[j] for j in I]+[0])
                rhs.append([Qmax])
            if endpoint:
                rows.append([0]*count+[1])
                rhs.append([-1,0,1])
            if cut:
                rows.append([mean[j] for j in I]+[1])
                rhs.append(cuts)
            # Factor once with exact Gauss-Jordan on an augmented identity.
            N=len(rows)
            cols=[solve(rows,[int(k==j) for k in range(N)]) for j in range(N)]
            if cols[0] is None:
                continue
            inv=list(zip(*cols))
            for b in product(*rhs):
                x=[sum(a*t for a,t in zip(r,b)) for r in inv]
                d=x.pop()
                if min(x)<0 or abs(d)>1:
                    continue
                if sum(h[j]*v for j,v in zip(I,x))>Qmax:
                    continue
                m1=d+sum(mean[j]*v for j,v in zip(I,x))
                if abs(m1)>Qmax:
                    continue
                vec=[Q(0)]*n
                for j,v in zip(I,x):
                    vec[j]=v
                result.add((tuple(vec),d,m1))
    return result


def mesh_value(nodes,vals,a,endpoint,profile,o,B,arm,sig,t,lb,beta):
    # Compute u^2 h(+-1/u) directly from the formulas, without the
    # verifier's precomputed matrices. Round roots DOWN on a finer scale
    # to avoid introducing artificial failures when comparing upper bounds.
    P,d,m1=profile
    e=sum(v*(P[2*j]+P[2*j+1]) for j,v in enumerate(vals))
    L=sum(P[2*j+1-o]*max(0,min(2,y)-2+a)+P[2*j+o]*max(0,a-y)
          for j,y in enumerate(nodes))
    bonus=(1-a)*(P[o]/8+P[1-o]/2) if endpoint else 0
    gamma=(2-e if arm==0 else Q(0)) if sig<0 else (e-L+bonus if arm==o else L)
    z=Q(1,2)+(Q(1,2)-lb[arm if sig<0 else 1-arm])*B
    beta=beta if sig<0 else Q(0)
    if not t:
        return (1-beta)/4
    v=1/t-1
    base=(1-beta)*((v+z)**2-max(0,z-v)**2)/4+(gamma-Q(1,2))*v
    for j,y in enumerate(nodes):
        base+=P[2*j+arm]*max(0,v-(max(0,2-y) if sig<0 else min(y,2)))
    sign=1-2*arm
    prev=0
    for k in range(1,2+ceil(2*(1+B))):
        total=max(0,sign*d) if k==1 else sign*d+min(k-1,1+B-sign*m1)
        coef=total-prev
        assert coef>=0
        prev=total
        if 2*v<=k+B:
            Lk=v*B/(k+B)
        else:
            R=(v-k)**2+k*B
            root=Q(isqrt((R.numerator<<120)//R.denominator),1<<60)
            Lk=(v-k+root)/2
        base+=coef*Lk/2
    return t*t*base


def low_audit():
    count=checks=0
    for B in low.EDGES[1:]:
        for plus in (False,True):
            nodes,vals,a=low.nodes(B,plus)
            profiles=vertices(nodes,1+B)
            assert profiles==set(low.profiles(nodes,1+B))
            count+=len(profiles)
            hist,recent=low.quadratic_data(nodes,B)
            for o in range(2):
                # A deterministic choice biased toward nontrivial supports.
                pick=max(profiles,key=lambda p:(sum(int(x>0) for x in p[0]),p[0][o],p))
                arms=low.base_rows(B,plus,nodes,vals,a,pick,hist,recent,o)
                lb=(Q(3,32),Q(7,16))
                for i,sig in product((0,1),(-1,1)):
                    beta=Q(-1,2) if i else Q(3,4)
                    kern=low.kernel(B,lb[i if sig<0 else 1-i],beta if sig<0 else Q(0))
                    for j,t in enumerate(low.POINTS):
                        test=mesh_value(nodes,vals,a,plus,pick,o,B,i,sig,t,lb,beta)
                        reported=Q(arms[i][int(sig>0)][j]+kern[j],low.D)
                        assert test<=reported<=test+Q(2,10**6)
                        checks+=1
    print("Low supports including d as a free column:",count)
    print("Selected scalar grid comparisons:",checks)


def det(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def disjoint(T,S):
    # For two nondegenerate triangles with disjoint interiors a separating
    # line through an edge of one triangle exists. Test all six lines.
    for U,V in ((T,S),(S,T)):
        for j in range(3):
            if all(det(U[j-1],U[j],v)<=0 for v in V):
                return True
    return False


def cover(obj,lo,hi):
    points=[a[0] for a in obj["vertices"]]
    assert all(lo<=x<=y<=hi for x,y in points)
    cells=[[points[i] for i in face] for face in obj["triangles"]]
    assert min(det(*c) for c in cells)>0
    assert sum(det(*c) for c in cells)==(hi-lo)**2
    assert all(disjoint(a,b) for a,b in combinations(cells,2))
    return len(cells),len(cells)*(len(cells)-1)//2


def occupation_audit():
    # Enumerate a common finite grid of v values, independently of the
    # binary dynamic program. Exactness on these instances follows because
    # the break hyperplanes of the piecewise linear objective are v_j=0,
    # v_j=r_j and v_j=v_{j+1}.
    trials=0
    for k in (2,3,4,5):
        tau=[(j+1)*(2**19+1) for j in range(k)]
        for r in product((0,3,8),repeat=k):
            def cost(v):
                tv=v[0]+v[-1]+sum(abs(a-b) for a,b in zip(v,v[1:]))
                return high.D*tv+sum(w*(max(a-b,0)*2+b)
                                     for w,a,b in zip(tau,r,v))
            opt=min(cost(v) for v in product(sorted(set(r+(0,))),repeat=k))
            assert high.occupation(r,tau)==ceil(Q(opt,2*high.D))
            trials+=1
    print("Small Abel objectives checked by direct enumeration:",trials)


def make_curve(p,h):
    # Work in the true x coordinate. Each row p is an outward derivative.
    a=[Q(s,high.P) for s in p]
    h=Q(h,high.D)
    ends=[Q(0)]
    for v,w in zip(a,a[1:]):
        ends.append(ends[-1]+(v+w)*h/2)
    @lru_cache(maxsize=None)
    def curve(x):
        assert x>=0
        j=min(len(a)-1,x//h)
        slope=(a[j+1]-a[j])/h if j+1<len(a) else Q(0)
        z=x-j*h
        return ends[j]+z*a[j]+z*z*slope/2,a[j]+z*slope,slope
    return curve


def maxquad(left,mid,right):
    # Reconstruct f(t)=a*t*t+b*t+c from three direct point evaluations.
    c=left
    a=2*(left-2*mid+right)
    b=right-left-a
    ans=max(left,right)
    if a<0 and 0<b<-2*a:
        ans=max(ans,c-b*b/(4*a))
    return ans


def stage_check(geom,item,side,j):
    m,tau,h,X=geom
    p,H,B,ref=item
    D,G,P=high.D,high.G,high.P
    x=[Q(t,D) for t in X[j]]
    start=sum(len(row) for row in X[:j])
    knots=B[side][start:start+len(x)]
    triples=[(Q(b,D),Q(d,P),Q(c,G)) for b,d,c in knots]
    u=make_curve(p[side][j],h[j])
    other=make_curve(p[1-side][j],h[j])
    v=make_curve(p[side][j+1],h[j+1])
    duration=Q(tau[j],D)
    H0=Q(H[j],G)
    m0=Q(m,D)
    J=len(p[side][j])-1
    @lru_cache(maxsize=None)
    def at(t):
        k=min(len(x)-2,bisect.bisect_right(x,t)-1)
        z=(t-x[k])/(x[k+1]-x[k])
        b,d,c=[a+(aa-a)*z for a,aa in zip(triples[k],triples[k+1])]
        first,deriv,_=u(t)
        constant=(first-v(t)[0])/duration-deriv-d-H0+(c/m0 if m0 else 0)
        return b,c,first,deriv+d,constant
    ys,ws=high.shock()
    half=len(ys)//2
    assert ys[half:2*half]==[-y for y in ys[:half]]
    assert ws[:half]==ws[half:2*half]
    residual=high.stage(geom,item,side,j,knots)
    count=hits=0
    chosen=[0,1,31,32,161,276,320,369,448,518,666,half-1]
    for idx in chosen+[i+half for i in chosen]+[2*half]:
        w=Q(ws[idx]-ref[side],P)
        y=Q(ys[idx],D) if ys[idx] is not None else None
        bp=set(x)
        if y is not None:
            bp.update(y+Q(k*h[j],D) for k in range(-J,J+1)
                      if 0<y+Q(k*h[j],D)<x[-1])
        partition=sorted(bp)
        @lru_cache(maxsize=None)
        def f(t):
            b,c,V,tangent,constant=at(t)
            val=constant-b*w
            if y is not None:
                shifted=u(t-y)[0] if t>=y else other(y-t)[0]
                val+=(shifted-V+tangent*y-c)/(y*y)
            return val
        best=Q(0)
        for a,b in zip(partition,partition[1:]):
            best=max(best,maxquad(f(a),f((a+b)/2),f(b)))
            hits+=1
        if not m and idx in (0,half):
            # Include both one-sided limits at interior primary knots.
            for a,b in zip(x,x[1:]):
                c=u((a+b)/2)[2]/2
                g=lambda t:at(t)[4]-at(t)[0]*w+c
                best=max(best,maxquad(g(a),g((a+b)/2),g(b)))
            if idx==0:
                best=max(best,at(Q(0))[4]-at(Q(0))[0]*w+other(Q(0))[2]/2)
        assert ceil(best*G)==residual[idx],(side,j,idx,best,residual[idx])
        count+=1
    return count,hits


def high_audit():
    ntri=npairs=nnode=narcs=0
    for band in range(5):
        geom,items,obj=high.load_band(band)
        m,tau,h,X=geom
        assert len(items)>1 and 100*min(tau)>=high.EDGES[band+1]*high.D
        lo,hi=high.domain(m)
        nt,np=cover(obj,lo,hi)
        ntri+=nt
        npairs+=np
        for group,side,j in ((0,0,0),(len(items)-1,1,len(tau)-1),
                             (len(items)//2,band%2,len(tau)//2)):
            u,v=stage_check(geom,items[group],side,j)
            nnode+=u
            narcs+=v
        print("High band",band,"covered and selected residuals reproduced",flush=True)
    print("Triangle count:",ntri,"pairwise separation tests:",npairs)
    print("Exact residual maxima on selected step nodes:",nnode,"pieces:",narcs)


if __name__=="__main__":
    low_audit()
    occupation_audit()
    high_audit()
    print("PASS")

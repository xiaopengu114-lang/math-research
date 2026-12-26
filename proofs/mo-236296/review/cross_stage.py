"""Independent formula checks for the high-variance verifier.

Run from the folder containing certificate/. All calculations use the
standard library. Checks every finite tail node and selected full position
slices of the residual inequalities. The authoritative exhaustive run is
verify_rational.py, not this diagnostic.
"""
from bisect import bisect_right
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, isqrt
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
sys.path.insert(0,str(Path.cwd()/"certificate"))
import verify_rational as ref

D,G,P=ref.D,ref.G,ref.P

def antiderivative(row,step):
    h=F(step,D)
    slopes=[F(v,P) for v in row]
    curv=[(q-p)/h for p,q in zip(slopes,slopes[1:])]+[F(0)]
    cumulative=[F(0)]
    for p,q in zip(slopes,slopes[1:]):
        cumulative.append(cumulative[-1]+h*(p+q)/2)
    def compute(x):
        assert x>=0
        k=min(x//h,len(slopes)-1)
        r=x-k*h
        deriv=slopes[k]+curv[k]*r
        return cumulative[k]+r*(slopes[k]+deriv)/2,deriv,curv[k]
    return compute

def quadr_max(a,mid,b):
    quad=2*(a+b-2*mid)
    lin=b-a-quad
    if quad<0 and 0<lin<-2*quad:
        return a-lin**2/(4*quad)
    return max(a,b)

def check_slice(geom,item,arm,j,tests):
    M,tau,step,X=geom
    p,H,B,level=item
    start=sum(len(xx) for xx in X[:j])
    rows=B[arm][start:start+len(X[j])]
    answer=ref.stage(geom,item,arm,j,rows)
    m=F(M,D)
    center=F(level[arm],P)
    duration=F(tau[j],D)
    fixed=F(H[j],G)
    grid=[F(t,D) for t in X[j]]
    data=[(F(b,D),F(d,P),F(c,G)) for b,d,c in rows]
    u=antiderivative(p[arm][j],step[j])
    opp=antiderivative(p[1-arm][j],step[j])
    v=antiderivative(p[arm][j+1],step[j+1])
    J=len(p[arm][j])-1
    h=F(step[j],D)
    @lru_cache(None)
    def state(x):
        k=min(bisect_right(grid,x)-1,len(grid)-2)
        frac=(x-grid[k])/(grid[k+1]-grid[k])
        b,d,c=(left+(right-left)*frac for left,right in zip(data[k],data[k+1]))
        f,df,_=u(x)
        g=v(x)[0]
        slope=df+d
        fixed_part=(f-g)/duration-slope-fixed+(c/m if m else 0)
        return b,c,f,slope,fixed_part
    ys,ws=ref.shock()
    intervals=0
    for idx in tests:
        y=None if ys[idx] is None else F(ys[idx],D)
        offset=F(ws[idx],P)-center
        def eval_at(x,limit=None):
            b,c,f,slope,fixed_part=state(x)
            t=fixed_part-b*offset
            if limit is not None:
                return t+limit/2
            if y is None:
                return t
            shifted=(u(x-y) if x>=y else opp(y-x))[0]
            return t+(shifted-f+slope*y-c)/y**2
        def scan(points,tiny=False):
            nonlocal intervals
            best=F(0)
            for l,r in zip(points,points[1:]):
                x=(l+r)/2
                limit=u(x)[2] if tiny else None
                best=max(best,quadr_max(eval_at(l,limit),eval_at(x,limit),
                                         eval_at(r,limit)))
                intervals+=1
            return best
        splits=set(grid)
        if y is not None:
            splits.update(y+k*h for k in range(-J,J+1) if 0<y+k*h<grid[-1])
        upper=scan(sorted(splits))
        if not m and y is not None and abs(y)==F(1,1024):
            upper=max(upper,scan(grid,True))
            if y>0:
                upper=max(upper,eval_at(F(0),opp(F(0))[2]))
        assert ceil(upper*G)==answer[idx],(arm,j,y,ceil(upper*G),answer[idx])
    return intervals

def primal_occupation(r,tau):
    # Minimize the unlayered TV objective on the original heights by DP.
    # Multiply the objective by 2D, with r already in G units.
    costs={0:0}
    for z,d in zip(r,tau,strict=True):
        costs={v:d*(2*max(0,z-v)+v)+min(total+D*abs(u-v) for u,total in costs.items())
               for v in {0,*r}}
    return ceil(F(min(total+D*v for v,total in costs.items()),2*D))

@lru_cache(None)
def ln(x):
    if x>2:
        return ln(F(2)) + ln(x/2)
    return logsmall(x)

def logsmall(x):
    assert 1<=x<=2
    r=(x-1)/(x+1)
    return 2*(sum(r**k/k for k in range(1,50,2))+r**51/(51*(1-r**2)))

def theta(v,mbar):
    # Integrate each of the two pieces against 1 and 1/D separately.
    z=1+v
    root=F(isqrt((z.numerator<<140)//z.denominator)+1,1<<70)
    ell=F(4,9)*(z*root+1+3*v/2)
    lead=v*v/4+ell
    b=F(16)
    a=max(b,v)
    t=lead/b**3
    i0=lead/(2*a**2)
    i1=lead/(3*a**3)
    if v>b:
        c=1/v+(ell-F(8,9))/v**3
        d=-3/(4*v*v)
        f=F(8,9)
        t=c+d*b+f/b**3
        i0+=c*(v-b)+d*(v**2-b**2)/2+f*(b**-2-v**-2)/2
        i1+=c*ln(v/b)+d*(v-b)+f*(b**-3-v**-3)/3
    price=(1+mbar/2)*t+F(3,8)*i0+F(21,32)*i1
    if v>=16:
        price+=F(1,16*32**2)
    if v==8192:
        price=max(price,F(288,1000))
    return price

def main():
    ys,ws=ref.shock()
    half=len(ys)//2
    expected=[2**k*(32+j)*32 for k in range(23) for j in range(32)]+[8192*D]
    assert ys==expected+[-t for t in expected]+[None]
    assert ws[:half]==ws[half:2*half] and ws[-1]==0
    picks=(0,1,31,32,204,287,319,320,321,352,447,448,449,half-2,half-1)
    tests=list(picks)+[j+half for j in picks]+[2*half]
    total=0
    for i in range(5):
        geom,items,_=ref.load_band(i)
        m,tau,h,X=geom
        ref_tail=ref.tail(min(tau))
        for k,t in enumerate(expected):
            direct=theta(F(t,D),F(min(tau),D))
            assert ceil(G*direct)<=ref_tail[k]==ref_tail[k+half]<=ceil(G*direct)+1
        assert ref_tail[-1]==ref_tail[half-1]
        for k in range(9):
            vals=[((r+k)**3*11+19*r+23*i)%57 for r in range(len(tau))]
            assert primal_occupation(vals,tau)==ref.occupation(vals,tau)
        c=0
        for item,j in ((items[0],0),(items[-1],len(tau)-1)):
            for arm in (0,1):
                c+=check_slice(geom,item,arm,j,tests)
        total+=c
        print("band",i,"full x-slices",4*len(tests),"intervals",c,
              "tail heights",len(expected),"Abel tests",9,flush=True)
    print("PASS",total,"quadratic intervals",20*len(tests),
          "slices",5*len(expected),"tail heights",45,"Abel tests")

if __name__=="__main__":
    main()

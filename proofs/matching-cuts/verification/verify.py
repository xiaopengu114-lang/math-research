"""Independent finite checks for the paper. Python 3.10+, standard library only.

All tests other than the tagged decimal diagnostics use exact integer or rational arithmetic.
They illustrate formulas and constructions, and do not replace asymptotic proofs.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, log, log2, sqrt

def eq(i, j):
    return int(i == j)

def wedge(i, j):
    return j-i

def verify_six():
    # A row and a column function for each of the three cuts B,C,D.
    # f=(x1,x2,x3,y1,y2,y3).  a and b are the endpoints in one side of the cut.
    cuts = [(1,1,-1),(1,-1,1),(1,-1,-1)]
    widths = [2,1,1]
    def sides(index, f):
        ans=[]
        for k in (1,-1):
            a,b,c = (f[j if s == k else j+3] for j,s in enumerate(cuts[index]))
            if index == 0:
                ans.append([eq(a,b)*eq(c,l) for l in (0,1)])
            else:
                ans.append([wedge(a,b)*eq(c,index-1)])
        return ans

    # An integral list of rank-one factors for the product of the rank indices.
    # phase 0 = same orientation, phase 1 = opposite orientation.
    def factors(m,n,phase):
        if m == n == 2:
            return [eq if phase == 0 else wedge]
        return [lambda i,j,u=u,v=v:eq(i,u)*eq(j,v)
                for u,v in product(range(m),range(n)) if (u+v)%2==phase]

    # Verify each crossed output as the product of a row function and a column
    # function, while checking the entire table, including zero entries.
    def contraction(P,R,h):
        return sum(x*y*h(i,j) for i,x in enumerate(P) for j,y in enumerate(R))
    values = list(product((0,1),repeat=6))
    table = {(i,x):sides(i,x) for i in range(3) for x in values}
    def Y(x):
        return int(x[:3] == x[3:])
    for x in values:
        assert sum(sum(p*q for p,q in zip(*table[i,x])) for i in range(3))==Y(x)
    def sl(x,s):
        return tuple(x[j if k==1 else j+len(s)] for j,k in enumerate(s))
    def negate(s):
        return tuple(-z for z in s)
    active=set()
    outputs={}
    for i,j,z in product(range(3),range(3),range(2)):
        s=cuts[i]+(cuts[j] if z==0 else negate(cuts[j]))
        assert s not in outputs
        fs=factors(widths[i],widths[j],z)
        rows,cols={},{}
        for x,y in product(values, repeat=2):
            P,V=table[i,x]
            R,T=table[j,y][::1 if z==0 else -1]
            f=x[:3]+y[:3]+x[3:]+y[3:]
            a,b=sl(f,s),sl(f,negate(s))
            row=tuple(contraction(P,R,h) for h in fs)
            col=tuple(contraction(V,T,h) for h in fs)
            assert rows.setdefault(a,row)==row and cols.setdefault(b,col)==col
        outputs[s]=(rows,cols)
    assert len(outputs)==18
    cancel=nonzero=0
    for x,y in product(values, repeat=2):
        f=x[:3]+y[:3]+x[3:]+y[3:]
        terms=[]
        for s,(rows,cols) in outputs.items():
            row,col=rows[sl(f,s)],cols[sl(f,negate(s))]
            assert len(row)==len(col)<=1
            terms.append(sum(a*b for a,b in zip(row,col)))
            if terms[-1]:active.add(s)
        assert sum(terms)==Y(x)*Y(y)
        cancel+=int(min(terms)<0)
        nonzero+=int(sum(terms)>0)
    assert nonzero==64
    print(f"Six pairs, d=2: 4096 entries, {nonzero} target ones, 18 allowed cuts, "
          f"{len(active)} active, {cancel} entries with cancellation. Exact match.")

def cap2(q,a,b):
    return max(max(0,a-q,b-q)**2,(a*a+b*b)/Q(2)-q*q)

def region(p,q,a,b,r):
    H=cap2(q,a,b)
    return H>=4*p*p or H+r*r>=4*p*p+q*q

def check_grid():
    # All dimensions and budgets are measured in integer half-units.
    # A strict witness is certified by T=t^2, Z=2tz. No floating roots are used.
    yes=no=inside=0
    for p,q in product(range(1,5),repeat=2):
        for a,b,r in product(range(0,14),repeat=3):
            H=cap2(q,a,b)
            if region(p,q,a,b,r):
                yes+=1
                X=min(H,4*p*p)
                Y=4*p*p-X
                if X:
                    direct=max(a,b)>=q and (max(a,b)-q)**2>=X
                    assert direct or a*a+b*b>=2*(X+q*q)
                    if min(a,b)==0:assert direct
                if Y:assert r*r>=Y+q*q
                if X and Y:inside+=1
            else:
                no+=1
                T=(Q(H)+min(4*p*p,4*p*p+q*q-r*r))/2
                assert 0<T<4*p*p and 4*p*p+q*q-T>r*r
                lower=a*a-T-q*q
                upper=T+q*q-b*b
                assert lower<upper
                # Choose a rational strictly between the bounds, with |Z| < 2tq.
                if lower<0<upper:
                    Z=0
                elif lower>=0:
                    assert lower*lower<4*T*q*q
                    Z=lower+(upper-lower)/2
                    while Z*Z>=4*T*q*q:Z=(lower+Z)/2
                else:
                    assert upper*upper<4*T*q*q
                    Z=upper-(upper-lower)/2
                    while Z*Z>=4*T*q*q:Z=(upper+Z)/2
                assert Z*Z<4*T*q*q and T+q*q+Z>a*a and T+q*q-Z>b*b
            if a==0:
                assert region(p,q,0,b,r)==(b>=2*p+q or r*r+max(0,b-q)**2>=4*p*p+q*q)
            if p==q and b==r:
                assert region(p,q,a,r,r)==(a>=3*p or a*a+3*r*r>=12*p*p)
    for p,q in product(range(1,9), repeat=2):
        for r in range(26):
            assert region(p,q,0,r,r)==(r*r-q*r>=2*p*p)
    print(f"Weighted grid: {yes+no} points. {yes} constructive ({inside} with two branches), "
          f"{no} strict rational witnesses. All boundary checks passed.")

def check_mean():
    # Signed squared budgets at leaves: nonpositive leaves are always removed.
    from random import Random
    rng=Random(20261225)
    def walk(w,b):
        assert sum(b)>=len(b)*sum(z*z for z in w)
        if len(w)==1:
            assert b[0]>=w[0]**2>0
            return
        v=w[-1]
        prev=[(a+c)/Q(2)-v*v for a,c in zip(b[::2],b[1::2])]
        walk(w[:-1],prev)
        for k,x in enumerate(prev):
            a,c=b[2*k:2*k+2]
            if x>0:
                assert a+c>=2*(x+v*v)
                if a<=0 or c<=0:
                    y=max(a,c)-x-v*v
                    assert y>=0 and y*y>=4*x*v*v
    tests=0
    for n in range(1,10):
        for _ in range(100):
            w=[rng.randrange(1,8) for _ in range(n)]
            E=sum(z*z for z in w)
            b=[rng.randrange(-E,3*E) for _ in range(1<<(n-1))]
            # Hit the exact mean-square threshold for each example.
            b[-1]+=len(b)*E-sum(b)
            walk(w,b)
            tests+=1
    print(f"Mean-square recursion: {tests} exact rational instances, 1 through 9 pairs.")

def check_fidelity():
    # Rational grid. Compare the flat rank tests to the four inverted cutoffs
    # at u > 0. All widths are measured in units of 1/20.
    p=20
    points=0
    for r,u in product(range(1,65), range(1,21)):
        direct = r >= 2*p+u
        two = direct or 2*r*r >= 2*(p*p+(p+u)**2)
        flat = [direct, two, region(p,u,0,r,r), region(p,u,r,r,r)]
        inverse = [u<=r-2*p, (u+p)**2<=max(0,r*r-p*p),
                   u<=r-Q(2*p*p,r), u*u<=max(0,r*r-2*p*p)]
        assert flat==inverse
        points+=1
    print(f"Harmonic example: four flat versus inverted tests on {points} exact rational points.")
    # This numerical integration is of a limiting distribution.
    # It is not a finite tensor-rank optimization.
    N=25000
    r=sqrt(3)
    counts=[0,0,0,0]
    for j in range(N):
        u=(j+0.5)/N
        costs=[2+u,sqrt(1+(1+u)**2),(u+sqrt(u*u+8))/2,sqrt(2+u*u)]
        for i,z in enumerate(costs):counts[i]+=z<r
    ref=[0,sqrt(2)-1,1/sqrt(3),1]
    assert all(abs(v/N-x)<=1/N for v,x in zip(counts,ref))
    print("Decimal quadrature at sqrt(3), 25000 bins:", [round(v/N,6) for v in counts])

def diagnostics():
    r=1.5
    g=5-r-sqrt(12-3*(r-1)**2)
    delta=g/6
    assert delta>0.02
    print(f"Decimal check only: g(1.5)={g:.9f}, g(1.5)/6={delta:.9f}.")
    # Finite bound, Lambda/Delta = 24 and B/Q = 1.
    k=1200
    t=1/(1+k)
    assert k*(1+k)<=2**24/(4*exp(1))
    rhs=log(3*(1+log2(2*exp(1)/t))/(t*log(2)))/k
    print(f"Decimal check only: Lambda/Delta >= 24, B/Q = 1, k = {k}: epsilon >= {1-rhs:.9f}.")

if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without -O so assertions remain active.")
    verify_six()
    check_grid()
    check_mean()
    check_fidelity()
    diagnostics()

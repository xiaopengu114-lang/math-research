"""Run with Python 3.10+ and no packages. Exact, finite checks only."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import permutations, combinations
from math import factorial as fac, prod, lcm, gcd

def check(ok, *where):
    if not ok:
        raise ArithmeticError(where)

def wt(n):
    return n.bit_count()

@cache
def b(n, t=0):
    # Original A329369 recurrence at t=0. Extra A379818 term at t=1.
    if not n:
        return 1
    u = n // 2
    if n % 2:
        return b(u, t)
    d = u & -u
    return b(u,t) + b(u-d,t) + b(n-d,t) + t*b(u//(2*d),t)

@cache
def c(n, i):
    if i < 0 or i > wt(n):
        return 0
    if not n:
        return 1
    u = n//2
    if not i:
        return c(u,0)*(1 if n%2 else 1+wt(u))
    if n%2:  # includes c(1,1)
        return c(u,i)+(wt(u)-i+2)*c(u,i-1)
    return (wt(u)-i+1)*c(n+1,i)

@cache
def x(n, j, t):
    if j < 0 or j > wt(n):
        return 0
    if not n:
        return 1
    u = n//2
    if n%2:
        return (j+1)*x(u,j,t)+x(u,j-1,t)
    return (j+1)*x(u,j,t)+((j+1)*(j+2)+t)*x(u,j+1,t)

@cache
def S(n,k):
    if k<0 or k>n: return 0
    if n==0: return 1
    return S(n-1,k-1)+k*S(n-1,k)

@cache
def s(n,k):
    if k<0 or k>n: return 0
    if n==0: return 1
    return s(n-1,k-1)-(n-1)*s(n-1,k)

def G(i,k,t):
    return prod(h*(h+1)+t for h in range(i+1,k+1))

def B(n,m,t):
    return b((2*n+1)<<m,t)

def system(k,t):
    # Solve the original, untransformed calibration system over Q.
    a=[[Q(b(((1<<i)-1)<<m,t)) for m in range(k+1)] for i in range(1,k+1)]
    det=Q(1)
    for j in range(k):
        pivot=next(i for i in range(j,k) if a[i][j])
        if pivot!=j:
            a[j],a[pivot]=a[pivot],a[j]
            det=-det
        z=a[j][j]
        det*=z
        a[j]=[v/z for v in a[j]]
        for i in range(k):
            if i!=j:
                a[i]=[v-a[i][j]*w for v,w in zip(a[i],a[j])]
    return [row[-1] for row in a],det

def formula(k,m,t):
    return sum((-1)**(k-i)*Q(fac(i)*G(i,k,t),fac(k))*s(i+1,m+1)
               for i in range(m,k+1))

def det(a):
    if len(a)==1:
        return a[0][0]
    return sum((-1)**j*v*det([r[:j]+r[j+1:] for r in a[1:]])
               for j,v in enumerate(a[0]) if v)

def check_smith():
    # Directly compute determinantal divisors. No factorization or row states.
    for p,q in [(2,3),(3,3)]:
        for t in (0,1,2,-2,-6):
            a = [[b((u<<q)+v,t) for v in range(1<<q)] for u in range(1<<p)]
            expected=1
            for k in range(1,min(1<<p,1<<q)+1):
                d=0
                for rows in combinations(range(1<<p),k):
                    for cols in combinations(range(1<<q),k):
                        d=gcd(d,det([[a[i][j] for j in cols] for i in rows]))
                expected*=abs(G(0,k-1,t)) if k<=1+min(p,q) else 0
                check(d==expected,"minors",p,q,t,k,d,expected)
                if d==0:  # all higher minors necessarily vanish
                    break
    print("GCD of minors in 10 integer cut matrices: OK")

def check_boundary():
    # Insert a unit error at one positive index of the otherwise correct row 1.
    for r in range(1,12):
        row=[0]*(r+1)
        row[0]=row[1]=1
        row[r]+=1
        for a in range(1,r):
            row=[1]+[row[i]+(a-i+2)*row[i-1] for i in range(1,r+1)]
        check(row[r]==b((1<<r)-1)+1,"missing initial value",r)
    print("Missing row-1 conditions, indices 1..11: OK")

def main():
    total=0
    for N in range(1,10):
        counts=Counter()
        for p in permutations(range(N)):
            mask=0
            for i in range(N-1):
                mask=2*mask+(p[i]>i)
            counts[mask]+=1
            total+=1
        for n in range(1<<(N-1)):
            check(counts[n]==b(n)==c(n,wt(n)), "permutation",N,n)
    print("Permutation census, sizes 1..9:",total,"permutations")
    # Count partial matchings independently. -1 is an unassigned row.
    for d in range(8):
        states=Counter()
        def walk(i, free, mask, holes):
            if i==d:
                states[mask,holes]+=1
                return
            walk(i+1,free,2*mask+1,holes+1)
            for z in free:
                walk(i+1,free-{z},2*mask+(z>i),holes)
        walk(0,set(range(d+1)),0,0)
        for n in range(1<<d):
            for j in range(d+1):
                check(states[n,j]==c(n,wt(n)-j),"partial",d,n,j)
    print("Partial injections, all words of lengths 0..7: OK")
    for n in range(4096):
        for m in range(11):
            expected=sum(fac(j+1)**2*S(m+2,j+2)*c(n,wt(n)-j)
                         for j in range(min(wt(n),m)+1))
            check(B(n,m,0)==expected,"master",n,m)
    print("A379817 unnormalized identity: 45056 pairs OK")
    for t in (0,1,2,3,6,12,60,-1,-3):
        common=1
        for k in range(13):
            r,det=system(k,t)
            check(det==prod((j+1)*G(0,j,t) for j in range(k)),"det",k,t)
            check(r==[-formula(k,m,t) for m in range(k)],"coefficients",k,t)
            if not t:
                check(r==[-s(k+2,m+2) for m in range(k)],"signed",k)
            common=lcm(common,*[v.denominator for v in r])
            check((common==1)==(t%lcm(*range(1,k+1))==0),"integrality",k,t)
            den=lcm(*[fac(k)//gcd(fac(k),fac(i)*G(i,k,t)) for i in range(k+1)])
            check(den==lcm(*[v.denominator for v in r]),"denominator",k,t)
            if t==1:
                for p in (2,5,11):
                    u,v=den,fac(k)
                    while v%p==0:
                        check(u%p==0,"prime",k,p)
                        u,v=u//p,v//p
                    check(u%p!=0,"excess",k,p)
            for n in [*range(256),*((1<<i)-1 for i in range(13))]:
                f=B(n,k,t)-sum(v*B(n,m,t) for m,v in enumerate(r))
                check(f==(k+1)*G(0,k,t)*x(n,k,t),"residual",n,t,k)
                if t==0:
                    check(f==fac(k+1)**2*c(n,wt(n)-k),"c",n,k)
                if n&(n+1)==0:
                    check(x(n,k,t)==S(wt(n)+1,k+1),"ones",n,k,t)
    print("Calibration systems k=0..12, 9 parameters: determinants, R, residuals, denominators OK")
    for t in (0,1,3,-2,-6,-12):
        for p in range(6):
            for q in range(6):
                for u in range(1<<p):
                    for v in range(1<<q):
                        rev=sum((1-((v>>i)&1))<<(q-1-i) for i in range(q))
                        z=sum(G(0,j,t)*x(u,j,t)*x(rev,j,t) for j in range(min(p,q)+1))
                        check(z==b((u<<q)+v,t),"cut",p,q,u,v,t)
    print("All cuts with lengths 0..5, 6 parameters including singular cases: OK")
    check_boundary()
    check_smith()
    print("R(2,1), R(2,2) for parameter 1:",*[str(v) for v in system(2,1)[0]])
    print("PASS (finite tests, not a proof)")

if __name__=="__main__":
    main()


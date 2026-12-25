"""Finite certificates for MO 420694.  Python >= 3.9, no libraries outside stdlib.

All interval and decision steps use integer or rational arithmetic.  The code
does not enumerate 823 million bins.  See the accompanying note for the two
analytic reductions (Mahler and the determinant bound) and the tower argument.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt

def check(test, label):
    if not test:
        raise ArithmeticError(label)

def atan_inv(q):
    # 64 alternating terms starting at j=0 give a lower bound.
    t = sum(F((-1)**j, (2*j + 1) * q**(2*j+1)) for j in range(64))
    return t, t + F(1,129*q**129)

a,b = atan_inv(5)
c,d = atan_inv(239)
S = 10**60
pi_lo = F(3141592653589793238462643383279502884197169399375105820974944, S)
pi_hi = pi_lo + F(1,S)
check(pi_lo < 16*a-4*d < 16*b-4*c < pi_hi, "Machin enclosure")

def root_bounds(y):
    k = isqrt(y.numerator * S*S // y.denominator)
    return F(k,S), F(k+1,S)

@lru_cache(None)
def radius(j):
    return root_bounds(F(1,2**j))

def error(n,m):
    # Return an enclosure for n-m*pi with m >= 0.
    return n-m*pi_hi, n-m*pi_lo

@lru_cache(None)
def sine(n,cosine=False):
    # Enclose |sin n|, or |cos n| using a half-period shift.
    # Use the degree-39 Taylor polynomial at a
    # rational point, the Lagrange remainder and the 1-Lipschitz bound.
    n = abs(n)
    if n == 0:
        return (F(1),F(1)) if cosine else (F(0), F(0))
    m = (int(n/pi_lo)+F(1,2)) if cosine else int(n/pi_lo+F(1,2))
    l,u = error(n,m)
    y = l
    t = y
    p = t
    for j in range(1,20):
        t *= -y*y / ((2*j)*(2*j+1))
        p += t
    w = abs(y)**40 / factorial(40) + u-l
    lo,hi = abs(p)-w, abs(p)+w
    check(0 < lo < hi < 1, ("sine precision",n))
    return F(int(lo*S), S), F(int(hi*S)+1, S)

def dyadic_offset(n,cosine=False):
    # sin(n)^2 strictly between 2^(-d-1) and 2^(-d).
    l,u = sine(n,cosine)
    check(l > 0, "nonzero argument required")
    j = 0
    while 2**(j+1)*u*u < 1:
        j += 1
    check(1 < 2**(j+1)*l*l and 2**j*u*u < 1, ("undecided bin",n))
    return j

# |sin n| > 1/(2 n^41) for n >= 5 follows from Mahler.
for n in range(1,5):
    check(2*sine(n)[0]*n**41 > 1, ("Mahler initial",n))
check(86+82*10 < 1024, "common negative-index cutoff at 2^10")

# A necessary condition on two offsets, enlarged by 10^-6 so that
# certification is robust.  No converse is assumed.
def edge(i,j):
    lo,hi = sine(j-i)
    tol = F(1,10**6)
    return (lo <= radius(i)[1] + radius(j)[1] + tol and
            radius(i+1)[0] <= hi + radius(j)[1] + tol)

adj = {i: [j for j in range(i+1,58) if edge(i,j)] for i in range(58)}
print("Possible later offsets (0 through 57)")
for i,ns in adj.items():
    if ns:
        print(i, *ns, sep=" ")
def cliques(candidates, size):
    if size == 0:
        yield ()
        return
    for i in candidates:
        for tail in cliques([j for j in candidates if j in adj[i]], size-1):
            yield (i,)+tail

five = (0,1,2,11,55)
check(list(cliques(range(58),5)) == [five], "five-clique uniqueness")
check(not list(cliques(range(58),6)), "six-clique exclusion")
check(not list(cliques(range(55),5)), "early graph")
print("Only five-clique:",five)

# Any integer h in 1..10^9 with |sin h| <= 2^(-55/2) + 2^-50
# satisfies |h-m*pi| < delta for nearest m.  The margin also covers
# a later phase perturbation.  Test by sin(delta) >= delta-delta^3/6.
P,Q = 411557987,131002976
V,W = 245850922,78256779
B = 2*P+55
delta = F(53,10**10)
check(radius(55)[1] + F(1,2**50) < delta-delta**3/6, "angle bound")
e0,e1 = error(P,Q)
check(P*W-Q*V == 1, "unimodular pair")
check(0 < e0 and e1 < F(254,10**11), "P-Q*pi")
# pi*(P*m-Q*h) = h*(P-Q*pi)-P*(h-m*pi).
check(-pi_lo < -P*delta and 10**9*e1 + P*delta < 2*pi_lo, "determinant")
check(0 < V < P and 2*P < 10**9 < 2*P+V, "complete residues")
candidates = [P,2*P,V,P+V]
for h,off in zip(candidates,[57,55,54,56]):
    check(dyadic_offset(h) == off, ("candidate offset",h))
    l,u=sine(h)
    check(radius(off+1)[1]+F(1,2**50) < l and
          u+F(1,2**50) < radius(off)[0], ("perturbation", h))
    print("Candidate",h,"has offset",off)
check(min(candidates)>1024, "negative indices with d>=55")
check(min(sine(h)[0] for h in range(1,46)) > 2*radius(55)[1], "short gap")

# If k > 0 and n < 0, Mahler gives |n|<1024.  The determinant
# test then gives d<55, so n>=-53.  Positive n <= k.
bins = {}
for n in range(-53,56):
    if n:
        k=n+dyadic_offset(n)
        if k>=1:
            bins.setdefault(k,[]).append(n)
check([(k,n) for k in bins for n in bins[k] if n<0] == [(2,-3)], "negative indices")
for r,first,inds in [(1,1,[1]),(2,2,[-3,2]),(3,8,[3,7,8]),(4,55,[44,53,54,55])]:
    check(next(k for k in range(1,56) if len(bins.get(k,()))>=r)==first, ("record",r))
    check(bins[first]==inds,("record indices",r))
    print("First",r,"at",first,"indices",inds)

check(B==823116029,"fifth record")
for j in five:
    l,u=sine(B-j)
    check(radius(j+1)[1]+F(1,10**10) < l and u+F(1,10**10)<radius(j)[0], ("safety at B",j))
    if j < 55:
        lo55,hi55=sine(55-j)
        check(radius(j+1)[1]+radius(55)[1] < lo55 and hi55+radius(55)[1] < radius(j)[0],
              ("whole phase shell 55",j))
    check(dyadic_offset(B-j) == j, ("B",j))
    # Print a certified enclosure for the normalized value, scaled by 10^12.
    l12=int(10**12*2**j*l*l)
    u12=int(10**12*2**j*u*u)+1
    print(f"d={j:2}: {l12} < 10^12 * 2^d sin^2(B-d) < {u12}")

check(100*65536<B and 100*B < 2**65536, "tower seeds")
check(2**14 > 100 and 2**10>100, "tower slack")

# Frequency.  On 0..321 the only five-clique remains the one ending
# at 55.  A union bound for all later shells costs at most 2^-161.
adj = {i:[j for j in range(i+1,322) if edge(i,j)] for i in range(322)}
check(list(cliques(range(322),5))==[five], "frequency graph")
check(not list(cliques(range(322),6)), "frequency graph (six)")
def asin_small(j):
    # All arcsin coefficients are nonnegative and <= 1.
    l,u=radius(j)
    f=lambda x:x+x**3/6+3*x**5/40
    return f(l),f(u)+u**7/(1-u*u)
v0,v1=asin_small(55)
w0,w1=asin_small(56)
base0,base1=2*(v0-w1)/pi_hi,2*(v1-w0)/pi_lo
low,high=base0,base1+F(1,2**161)
L=int(low*10**47)
check(F(L,10**47)<low<high<F(L+1,10**47),"density enclosure")
check(1017971081*high<1<1017971082*low,"reciprocal density")
print(f"Frequency: {L} < 10^47 * P(X>=5) < {L+1}")

# Cosine.  If |cos n|<=2^(-55/2), take an odd m with
# |2n-m*pi|<2*delta.  b=P*m-Q*(2n) is odd and lies in [-1,3].
# Write 2n=a*P+b*V.  Then a is even.
C=1191892412
limit=C-55
check(2*limit*e1+2*P*delta<4*pi_lo and 2*P*delta<2*pi_lo, "cosine determinant")
check((P%2,Q%2,V%2,W%2)==(1,0,0,1), "parity")
cos_rows=[]
for b0 in [-1,1,3]:
    check(-2*P+b0*V<0 and 8*P+b0*V>2*limit, "range for a")
    for a0 in range(-2,9,2):
        n=(a0*P+b0*V)//2
        if 0<n<=limit:
            cos_rows.append((n,dyadic_offset(n,True)))
cos_rows.sort()
check([n for n,d0 in cos_rows if d0==55]==[limit], "cosine first five")
check(max(d0 for n,d0 in cos_rows)<=61 and min(n for n,d0 in cos_rows)>1024,
      "cosine cutoff")
print("Cosine candidates (n,offset):",cos_rows)
cbins={}
for n in range(-60,312):
    if n:
        k=n+dyadic_offset(n,True)
        if k>=1:
            cbins.setdefault(k,[]).append(n)
check([(k,n) for k in cbins for n in cbins[k] if n<0] == [(4,-11)], "cosine negative")
for r,first,inds in [(1,2,[1]),(2,4,[-11,2]),(3,19,[14,18,19]),(4,311,[300,309,310,311])]:
    check(next(k for k in range(1,312) if len(cbins.get(k,()))>=r)==first, ("cos record",r))
    check(cbins[first]==inds, ("cos record indices",r))
    print("Cosine first",r,"at",first,"indices",inds)
check(all(dyadic_offset(C-j,True)==j for j in five), "cosine fifth witness")
print("Cosine first 5 at",C)

# Reverse direction: k = -K, n = -h.  For h>=1, K=h-d.  For
# 0<=K<=B-110 (or C-110), h is below U by (7) and monotonicity
# of x-86-82*log2(x) for x>=1024.
U=limit+5000
check(B-110+86+82*30<10**9<2**30, "reverse sine cutoff")
check(C-110+86+82*31<U<2**31, "reverse cosine cutoff")
check(2*U*e1+2*P*delta<4*pi_lo, "extended cosine determinant")
extra=[]
for b0 in [-1,1,3]:
    check(8*P+b0*V>2*U, "extended range for a")
    for a0 in range(-2,9,2):
        h=(a0*P+b0*V)//2
        if 0<h<=U:
            extra.append((h,dyadic_offset(h,True)))
check(sorted(extra)==cos_rows, "no new candidates at reversed cosine cutoff")
for cosine,small,k5,ex in [
        (False,33,B-110,[(1,[-1]),(9,[-10,-22]),(11,[-11,-12,-13]),
                         (33,[-33,-34,-35,-44])]),
        (True,289,C-110,[(1,[0]),(3,[-3,-4,-8]),(3,[-3,-4,-8]),
                        (289,[-289,-290,-291,-300])])]:
    rev={0:[0],1:[0]} if cosine else {}
    for h in range(1,small+62):
        K=h-dyadic_offset(h,cosine)
        if K>=0:
            rev.setdefault(K,[]).append(-h)
    check(rev.get(0,[])==([0,-1,-2] if cosine else []),"k=0")
    for r,(k,inds) in enumerate(ex,1):
        check(next(j for j in range(1,small+1) if len(rev.get(j,()))>=r)==k,
              ("reverse first record",r))
        check(rev[k]==inds,"reverse indices")
    check(all(dyadic_offset(k5+j,cosine)==j for j in five),"negative fifth")
    print("Reverse",("cos" if cosine else "sin"),"first five absolute k:",
          [k for k,inds in ex]+[k5],"at zero:",rev.get(0,[]))
# Exact interval enclosures for the joint distribution.  The finite model
# has a half-open endpoint convention; endpoints have measure zero.
from math import comb
from collections import defaultdict

D,unit=160,10**36
@lru_cache(None)
def ang(j):
    # Return lower and upper bounds on arcsin(2^(-j/2)) / pi.
    if j<=1:
        return (F(1,2**(j+1)),)*2
    terms=1+120//j
    p=sum(F(comb(2*i,i),(2*i+1)*2**((j+2)*i)) for i in range(terms))
    l,u=radius(j)
    return l*p/pi_hi, u*(p+F(2,2**(j*terms)))/pi_lo

events=defaultdict(lambda:[0,0])
def rounded(x,y):
    f=int(x*unit)
    check(F(f-1,unit)<x<=y<F(f+2,unit),"endpoint enclosure")
    return f%unit
def ep(d,j,sign):
    lo,hi=ang(j)
    if sign<0:
        lo,hi=-hi,-lo
    return rounded(d/pi_hi+lo,d/pi_lo+hi)
for d in range(D):
    for side in [1,-1]:
        lo,hi=ep(d,d+1,side),ep(d,d,side)
        if side<0:
            lo,hi=hi,lo
        for c in [0,1]:
            x,y=(lo+c*(unit//2))%unit,(hi+c*(unit//2))%unit
            check(x!=y,"arc retained")
            events[x][c]+=1
            events[y][c]-=1
            if y<x:
                events[0][c]+=1
                events[unit][c]-=1
J=defaultdict(int)
x=y=last=0
for q,(p1,p2) in sorted(events.items()):
    if q>last:
        J[x,y]+=q-last
    x,y,last=x+p1,y+p2,q
check(x==y==0 and last==unit and sum(J.values())==unit,"phase sweep")
check(all(i>=0 and j>=0 and J[i,j]==J[j,i] for i,j in list(J)),"phase symmetry")
err=F(16*D,unit)+F(2,2**(D//2))
def display(label,num):
    places=18
    L=(F(num,unit)-err)*10**places
    H=(F(num,unit)+err)*10**places
    z=L.numerator//L.denominator
    check(z+1>H,("rounding",label))
    print(f"{label}: {z} < probability * 10^{places} < {z+1}")
for i in range(6):
    display(f"P(X={i})",sum(v for (x,y),v in J.items() if x==i))
display("P(X=Y)",sum(v for (x,y),v in J.items() if x==y))
display("P(X>=2,Y>=2)",sum(v for (x,y),v in J.items() if min(x,y)>=2))
check(not J[0,0],"zero-zero impossible")
# Rigorous digit lower bound and leading digits of the sixth density.
def ln_pos(x):
    # 1 <= x <= 2.  Expand 2 atanh((x-1)/(x+1)).
    check(F(1)<=x<=F(2),"log range")
    z=F(x-1,x+1)
    s=2*sum(z**(2*i+1)/(2*i+1) for i in range(36))
    return s,s+3*z**73
l2,u2=ln_pos(F(2))
l54,u54=ln_pos(F(5,4))
l10,u10=3*l2+l54,3*u2+u54
check((B-2)*l2>82*3021739*u10, "decimal digit lower bound")
check(B-2>82*10038000 and 10038000*l2>3021739*u10,"rounded digit threshold")

# 2^(B/2) p_6 = 2(1-1/sqrt(2))/pi with absolute error below 10^-50.
# The error follows from the series remainder and no new six-clique
# through d=10^9.  Multiply by eight to bring it into [1,2].
c0=2*(1-radius(1)[1])/pi_hi - F(1,10**50)
c1=2*(1-radius(1)[0])/pi_lo + F(1,10**50)
# Use shorter rounded arguments to keep the rational powers small.
def down(x):
    return F(int(x*10**30),10**30)
def up(x):
    return down(x)+F(1,10**30)
m0=ln_pos(down(8*c0))[0] - 3*u2 - B*u2/2 + 123891309*l10
m1=ln_pos(up(8*c1))[1] - 3*l2 - B*l2/2 + 123891309*u10
check(ln_pos(F(89161574678,8*10**10))[1]+3*u2 < m0 < m1 <
      ln_pos(F(89161574679,8*10**10))[0]+3*l2, "sixfold density")
print("8.9161574678 < 10^123891309 P(X>=6) < 8.9161574679")
print("All finite certificates passed.")

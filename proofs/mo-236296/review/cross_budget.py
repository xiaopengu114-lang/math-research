"""Additional low-band budget run with new arithmetic and a direct g formula.

Use from the directory containing certificate/. Shares only nodes and the
list of profiles with the original verifier. Their geometry is checked
separately by cross_low.py. Expected aggregates need not equal the published
counts for the original 10^7 arithmetic, since this test uses 2^46.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil,isqrt,lcm
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Keep assertions enabled")
sys.path.insert(0,str(Path.cwd()/"certificate"))
import verify_low_exact as low

S=2**46
N=128
T=1024
MAXVAL=F(99,100)
BETA=tuple(map(F,(0,F(1,2),1,F(-1,2),F(1,4),F(3,4),F(-1,4),-1)))
U=[F(j,N) for j in range(N+1)]
LINEAR=[int(S*x*(1-x)) for x in U]
SECANT=6*S//N**2
assert SECANT*N**2==6*S

def history_row(k,B):
    row=[0]
    for x in U[1:]:
        v=1/x-1
        if 2*v<=k+B:
            value=B*v/(k+B)
        else:
            square=(v-k)**2+k*B
            root=F(1+isqrt((square.numerator<<104)//square.denominator),2**52)
            assert root**2>=square
            value=(v-k+root)/2
        row.append(ceil(S*x*x*value))
    return row

def current(h):
    return [0]+[ceil(S*x*x*max(0,1/x-1-h)) for x in U[1:]]

@lru_cache(maxsize=4096)
def first_passage(z,beta):
    a=(1-beta)
    result=[ceil(S*a/4)]
    for x in U[1:]:
        v=1/x-1
        halfg=z*v if v<=z else (z+v)**2/4
        result.append(ceil(S*a*x*x*halfg))
    return result

def weighted(terms):
    den=lcm(*(F(c).denominator for c,_ in terms))
    v=[0]*(N+1)
    for c,row in terms:
        z=c*den
        assert z==int(z)
        if z:
            z=int(z)
            v=[i+z*j for i,j in zip(v,row,strict=True)]
    return [-(x//-den) for x in v]

def signed_tables(q,plus,a,ys,values,history,recent,row,o):
    x,delta,t=row
    nonzero=[(i%2,i//2,mass) for i,mass in enumerate(x[:-2]) if mass]
    e=sum(values[k]*mass for i,k,mass in nonzero)
    L=sum(mass*max(0,a-ys[k] if i==o else a-2+min(2,ys[k]))
          for i,k,mass in nonzero)
    bonus=sum(mass*(1-a)/(8 if i==o else 2) for i,k,mass in nonzero
              if plus and k==0)
    out=[]
    for side,sign in enumerate((1,-1)):
        # Recover c_ik from the partial sums they have to dominate.
        sums=[F(0),max(0,delta*sign)]
        sums.extend(sign*delta+min(k,q-sign*t) for k in range(1,len(history)))
        terms=[]
        for j,grid in enumerate(history):
            c=sums[j+1]-sums[j]
            assert 0<=c<=1
            terms.append((F(c,2),grid))
        cminus=(2-e) if side==0 else F(0)
        cplus=(e-L+bonus) if side==o else L
        base=[]
        for inward,c in enumerate((cminus,cplus)):
            assert c<=3
            tab=terms+[(mass,recent[inward][k]) for i,k,mass in nonzero if i==side]
            base.append(weighted(tab+[(c-F(1,2),LINEAR)]))
        out.append(base)
    return out

@lru_cache(None)
def denominators(z):
    indices=list(range(N+1))+list(range(0,-N-1,-1))
    return [(N*T+j*z)**2 for j in indices]

def search(data,A):
    # For a fixed active signed grid coordinate x the derivative has the
    # sign of theta-A*x. Keep only costs of tested feasible quadratics.
    lo,hi=(-511,511) if A else (0,0)
    best=None
    while lo<=hi:
        z=(lo+hi)//2
        top,bot,index=0,1,0
        for i,(num,den) in enumerate(zip(data,denominators(z),strict=True)):
            if num*bot>top*den:
                top,bot,index=num,den,i
        theta=F(z,T)
        x=F(index if index<=N else N+1-index,N)
        value=F(top*(N*T)**2,bot*S)*(1+theta*theta/A if A else 1)
        if best is None or value<best:
            best=value
        if theta<A*x:
            lo=z+1
        elif theta>A*x:
            hi=z-1
        else:
            break
    return best

def price_rectangle(A,B,base):
    @lru_cache(None)
    def price(side,left,right,beta):
        out=first_passage(F(1,2)+(F(1,2)-left)*B,beta)
        inward=first_passage(F(1,2)+(F(1,2)-right)*B,F(0))
        data=[x+y+SECANT for x,y in zip(base[side][0],out,strict=True)]
        data.extend(x+y+SECANT for x,y in zip(base[side][1],inward,strict=True))
        return search(data,A)
    # Iterative dyadic decomposition, each accepted cell charged by area.
    queue=[((F(0),F(0)),(F(1,2),F(1,2)),0)]
    accepted=0
    peak=0
    area=0
    while queue:
        lower,upper,depth=queue.pop()
        selected=[None,None]
        for beta in BETA[:1 if not depth else 3 if depth<3 else len(BETA)]:
            for arm in (0,1):
                if beta and not lower[arm] and upper[arm]==F(1,2):
                    continue
                if beta<0 and not lower[arm]:
                    continue
                reserve=beta*(lower[arm] if beta<0 else upper[arm])/2
                p=reserve+price(arm,lower[arm],lower[1-arm],beta)
                if selected[arm] is None or p<selected[arm]:
                    selected[arm]=p
            if sum(selected)<=MAXVAL:
                accepted+=1
                peak=max(peak,sum(selected))
                area+=(upper[0]-lower[0])*(upper[1]-lower[1])
                break
        else:
            assert depth<14
            k=int((upper[0]-lower[0])*8<upper[1]-lower[1])
            mid=(upper[k]+lower[k])/2
            l,r=list(lower),list(upper)
            l[k]=r[k]=mid
            queue.append((tuple(l),upper,depth+1))
            queue.append((lower,tuple(r),depth+1))
    assert area==F(1,4)
    return accepted,peak

def run(A,B):
    history=[history_row(j,B) for j in range(1,ceil(2*(1+B))+2)]
    maximum=F(0)
    count=0
    for plus in (True,False):
        ys,values,a=low.nodes(B,plus)
        recent=([current(max(0,2-y)) for y in ys],
                [current(min(2,y)) for y in ys])
        for row in low.profiles(ys,1+B):
            for o in (0,1):
                base=signed_tables(1+B,plus,a,ys,values,history,recent,row,o)
                leaves,cost=price_rectangle(A,B,base)
                count+=leaves
                maximum=max(maximum,cost)
    assert maximum<=MAXVAL
    print("upper",B,"leaves",count,"max_x_1e9",ceil(maximum*10**9),flush=True)
    return count,maximum

if __name__=="__main__":
    results=[run(A,B) for A,B in zip(low.EDGES,low.EDGES[1:])]
    print("PASS",sum(k for k,p in results),"leaves, overall upper x 1e9",
          ceil(max(p for k,p in results)*10**9))

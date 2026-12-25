"""Check the tables as printed, allowing for all displayed rounding errors.
Python 3.9+, no third-party packages. This checks the small consequences of
the rows, not their huge determinant or pi. See README.md for the full test.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import json
import verify420694 as v
from sixth.digit_bound import pow2

def check(ok, msg):
    if not ok:
        raise ArithmeticError(msg)

def around(z):
    err = Q(1, 10**15)
    return Q(z) - err, Q(z) + err

def interval(a, u, b, w):
    values = [a*t+b*s for t in u for s in w]
    return min(values), max(values)

def size(z):
    return max(map(abs,z))

def run():
    counts = [len(list(v.cliques(range(322),i))) for i in range(1,7)]
    check(counts == [322,327,106,25,1,0], "clique counts")
    check([i for i in v.adj if v.adj[i]] == [*range(12),13], "active rows")
    print("Clique counts", counts)
    for b, inds, ds in [(-1,[2,4,6],[54,53,52]), (1,[0,2,4],[56,61,57]), (3,[0,2,4],[53,54,55])]:
        got = [a for a in range(0,7,2) if 0<a*v.P+b*v.V<=2*v.limit]
        check(got == inds and ds == [v.dyadic_offset((a*v.P+b*v.V)//2,True) for a in got], "cosine list")
    f = Path(__file__).parent / "sixth" / "r6_cert.json"
    data = json.loads(f.read_text(encoding="ascii"))
    Y = [around(z) for z in ["0.647853801524287","0.672009086533124"]]
    X = [around(z) for z in ["-4.074297178878132","0.623023168495346"]]
    for i,row in enumerate(data["rows"]):
        for key,I in [('y',Y[i]),('x',X[i])]:
            l,h = row[key]
            check(I[0]<Q(l,data["scale"])<=Q(h,data["scale"])<I[1],"printed row")
        check(row["parity"]==[i,1-i],"parity")
    check(data["det"]==-1,"determinant")
    bounds = [(16*size(X[i])+2*size(Y[i]))//3 for i in [1,0]]
    check(bounds==[3,22],"printed search bounds")
    points = [[],[],[],[]]
    hits = [[],[]]
    cospar = []
    for a,b in product(range(-3,4),range(-22,23)):
        if (a,b)==(0,0):
            continue
        l,h = interval(a,Y[0],b,Y[1])
        u,w = interval(a,X[0],b,X[1])
        if h<=0 or l>16 or u>2 or w< -2:
            continue
        bot,top = sorted(map(abs,[u,w]))
        check(a>=0 and 0<l<=h<16 and u*w>0 and bot>Q(49,1000) and top<2,"rectangle")
        points[a].append(b)
        if l<Q(7,5):
            check((a,b) in [(0,1),(0,2)], "short list")
            check(bot*(1-Q(1,2**100))>(Q(62,100) if b==1 else Q(121,100)),"short lower")
            if b==1:
                check(top<Q(63,100),"short upper")
        for s in [1,2]:
            if s==2:
                if a%2!=1 or b%2!=0:
                    continue
                cospar.append((a,b))
            lo = (bot*(1-Q(1,2**100))/s)**2
            hi = (top/s)**2
            if Q(1,4)<lo<=hi<Q(1,2):
                hits[s-1].append((l,h,a,b))
            else:
                check(hi<Q(1,4) or lo>Q(1,2),"annulus boundary")
    check(points==[list(range(a,b+1)) for a,b in [(1,3),(4,9),(10,16),(17,20)]],"coefficient ranges")
    check(cospar==[(1,4),(1,6),(1,8),(3,18),(3,20)],"parities")
    check([[p[2:] for p in sorted(h)] for h in hits]==[[(0,1),(2,12),(2,14)],[(3,18)]],"qualifying points")
    print("Coefficient rows",points,"cosine parity",cospar)
    l,h,k=pow2(411558014)
    check(k>20, "decimal rounding")
    for s,items in enumerate(hits,1):
        a,b,r,t=sorted(items)[0]
        check(all(b<i[0] for i in sorted(items)[1:]),"first")
        lo=l*a//s-1
        hi=h*b//s+2
        check(len(str(lo))==len(str(hi)) and len(str(lo))+k==[123891307,123891309][s-1],"length")
        print("s",s,"winner",(r,t),"digits",len(str(lo))+k)
    print("Published table precision suffices for all small decisions.")
if __name__=="__main__":
    run()

"""Recheck the *small* lattice enumeration from the supplied enclosures.
Python >=3.9. No external modules. This part is conditional on the two integer
rows, their parity, their determinant and the intervals recorded in the JSON.
For a complete check use records.py, cert_pi.py, verify420694.py and the proof.
"""
import itertools
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

def check(ok,why):
    if not ok: raise ArithmeticError(why)

def interval_cert(path):
    data=json.loads(Path(path).read_text(encoding='ascii'))
    d=data['d']
    t=d//2
    C=data['C']
    check((d,data['cut']) in [(55,321),(823116029,10**9)],'unsupported offset')
    check(27<=t and d==2*t+1 and data['cut']+1>2*t+84,'upper cutoff')
    check(1<=C<=2**20 and abs(data['det'])==1,'rectangle, determinant')
    A,B=data['rows']
    W=data['scale']
    def q(row,item):
        a,b=[Q(x,W) for x in row[item]]
        check(0<=b-a<=Q(1,2**90),'precision')
        return a,b
    xa,ya,xb,yb=q(A,'x'),q(A,'y'),q(B,'x'),q(B,'y')
    def mx(z):return max(map(abs,z))
    def sm(i,u,j,v):
        w=[i*z+j*p for z in u for p in v]
        return min(w),max(w)
    def bound(x,y):
        # Use pi>3, adding one for a deliberately enlarged search.
        return int((C*mx(x)+2*mx(y))/3)+1
    r,s=bound(xb,yb),bound(xa,ya)
    check(r*s<2000000,'unusually large rectangle')
    check((r-1,s-1)==tuple(data['bounds']),'coefficient bounds')
    # The rounding margin is >= U^-2 with U=2^t. At |x|<2.1,
    # the relative error from sin z in place of z is <= U^-2.
    safe=1-Q(1,2**min(2*t,100))
    total=0
    out=[[],[]]
    early=[]
    cos_pairs=[]
    for a,b in itertools.product(range(-r,r+1),range(-s,s+1)):
        if not (a or b):continue
        y=sm(a,ya,b,yb)
        if y[1]<=0 or y[0]>C:continue
        x=sm(a,xa,b,xb)
        bot,top=min(map(abs,x)),mx(x)
        if bot>2 and x[0]*x[1]>0: continue
        check(y[0]>0 and x[0]*x[1]>0 and bot>Q(1,2**40) and top<Q(21,10),
              'uncertain sign or proximity')
        total+=1
        par=tuple((a*p+b*q)%2 for p,q in zip(A['parity'],B['parity']))
        if d==823116029:
            check(bot>Q(49,1000),'explicit minimum residual')
            if y[0]<=Q(7,5):
                early.append((a,b))
                if (a,b)==(0,1):
                    check(bot*safe>Q(62,100) and top<Q(63,100),'sevenfold margin')
                else:
                    check(bot*safe>Q(121,100),'sevenfold exclusion')
            if par==(0,1):
                cos_pairs.append((a,b))
        for f in [0,1]:
            if f==1 and par!=(0,1): continue
            lo=(bot*safe/(1+f))**2
            hi=(top/(1+f))**2
            if Q(1,4)<lo<=hi<Q(1,2): out[f].append((y,a,b,x))
            else: check(hi<Q(1,4) or Q(1,2)<lo,'ambiguous sector')
    check(total==data['count'] and list(map(len,out))==data['counts'],'counts')
    check(2*(86+82*(27+20))<2**(27-6),'reverse cutoff base')
    # For t>=27, 2^(t-6) > 2(86+82(t+20)) by induction.
    # At h=C*2^t the gap over either winner is greater than this.
    # h-2(86+82log2 h) is increasing thereafter. This proves the same
    # enumeration also suffices on the negative side.
    for f,L in enumerate(out):
        L.sort()
        (lo,hi),i,j,x=L[0]
        check(hi<C-Q(1,64) and all(u[0][0]>hi for u in L[1:]),'least h')
        check([i,j]==data['best'][f][:2],'different winner')
        check(lo>Q(1,64) and 2**(27-6)>2*55,'positive reversed record')
        print(('sin','cos')[f], 'winning pair', (i,j),
              'normalized h in', str(lo),str(hi))
    if d==823116029:
        check(C==16 and early==[(0,1),(0,2)],'sevenfold short list')
        check([(a,b) for y,a,b,x in sorted(out[0])]==[(0,1),(2,12),(2,14)],'sine list')
        check(cos_pairs==[(1,4),(1,6),(1,8),(3,18),(3,20)],'odd-even list')
        check([(a,b) for y,a,b,x in out[1]]==[(3,18)],'cosine list')
        check(ya[0]>0 and ya[1]<yb[0] and yb[1]<Q(673,1000),
              'orientation of successive best approximations')
        check(xa[1]<-4 and Q(62,100)<xb[0]<xb[1]<Q(63,100),'convergent errors')
        check(t>100 and d*1000<2**100 and Q(673,1000)+Q(1,1000)<Q(7,10),
              '2R < 1.4 U')
        check((1+Q(1,2**20))*Q(121,100)<Q(199,100) and
              (Q(121,100)-Q(1,2))**2>Q(1,2),'adjacent sine perturbation')
        print('Sevenfold separation and margin checks passed.')
    print('offset',d,'rectangle',C,'included pairs',total,'shell counts',*map(len,out))
    print('Small-enclosure tests passed. The basis and pi require separate verification.')

if __name__=='__main__':
    if len(sys.argv)==1:
        for name in ['r5_cert.json','r6_cert.json']:
            interval_cert(Path(__file__).with_name(name))
    else:
        for path in sys.argv[1:]:interval_cert(path)

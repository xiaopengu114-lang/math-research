"""Leading decimal digits from the small enclosures by rounded integer powers.
No MPFR and no large integer files are used. Requires the separately checked
basis intervals in r6_cert.json. Repeated squaring keeps at most 81 digits.
"""
from pathlib import Path
from fractions import Fraction
import json,sys

def require(v):
    if not v: raise ArithmeticError("interval verification failure")

def pow2(n):
    if n==0:return 1,1,0
    a,b,k=pow2(n//2)
    a,b,k=(a*a)<<(n%2),(b*b)<<(n%2),2*k
    shift=max(len(str(b))-80,0)
    ten=10**shift
    return a//ten, -((-b)//ten), k+shift

def verify(path):
    data=json.loads(Path(path).read_text(encoding='ascii'))
    t=(data['d']-1)//2
    require(t==411558014)
    u,v,k=pow2(t)
    require(0<u<=v and k>20)
    print('U=2^t in',u,v,'times 10^',k)
    for i,best in enumerate(data['best']):
        a,b,y=best[:3]
        require((a,b)==[(0,1),(3,18)][i])
        def term(j):
            lo,hi=data['rows'][j]['y']
            return (lo,hi)
        require(y[0]==a*term(0)[0]+b*term(1)[0] and y[1]==a*term(0)[1]+b*term(1)[1])
        # Both signed distances h/s +/- D are between the following bounds
        # times 10^k. Rounding out by 1 absorbs D because D<10^k.
        den=data['scale']*(1+i)
        lo=u*y[0]//den-1
        hi=v*y[1]//den+2
        lead=str(lo)[:28]
        require(lead==str(hi)[:28] and len(str(lo))==len(str(hi)))
        digits=k+len(str(lo))
        print(('X','Y')[i],digits,'digits, first 28:',lead)
        if len(sys.argv)>1:
            ref=json.loads(Path(sys.argv[1]).read_text(encoding='ascii'))[('X','Y')[i]]
            require(ref['digits']==digits and ref['first'].startswith(lead))
if __name__=='__main__':
    verify(Path(__file__).with_name('r6_cert.json'))

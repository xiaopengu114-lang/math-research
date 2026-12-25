"""Approximate half-GCD in 2 dimensions. The final basis is checked separately.
The recursion uses leading bits. Every step is unimodular, even if the quotients
depart slightly from the exact continued fraction near an endpoint.
"""
import sys, os, math, hashlib, time
from pathlib import Path
import gmpy2 as g
from res420 import stamp
from large_pi import slow_priority

I=(1,0,0,1)
BASE=380
REPORT=10485760
guard=40
pos=0
bits_target=0
last=time.monotonic()
def multiply(A,B):
    a,b,c,d=A
    p,q,r,s=B
    return a*p+b*r, a*q+b*s, c*p+d*r, c*q+d*s

def hg(a,b,t):
    """Unimodular R so R(a,b) has scale around a / 2**t, with a >= b >= 0.
    A rare large partial quotient may make the two final scales far apart.
    """
    global pos,last
    n=a.bit_length()
    if t<=0 or b.bit_length()<=n-t:
        return I
    trim=n-(2*t+guard)
    if trim>0:
        a,b=a>>trim,b>>trim
        n-=trim
    # For small inputs use a plain Euclidean loop. Order of entries of
    # matrices is fixed by their action on column vectors.
    if t<=BASE:
        x,y=int(a),int(b)
        p,q,r,s=I
        goal=n-t
        while y.bit_length()>goal:
            z,rem=divmod(x,y)
            x,y=y,rem
            p,q,r,s=r,s,p-z*r,q-z*s
        pos+=t
        return (g.mpz(p),g.mpz(q),g.mpz(r),g.mpz(s))
    m=t//2
    M=hg(a,b,m)
    p,q,r,s=M
    x=p*a+q*b
    y=r*a+s*b
    del a,b
    if x<0:
        p,q,x=-p,-q,-x
    if y<0:
        r,s,y=-r,-s,-y
    if x<y:
        p,q,r,s,x,y=r,s,p,q,y,x
    if y.bit_length()<=n-t:
        return p,q,r,s
    # One full step removes any skipped large quotient. For near-cancellation
    # handle a second step if necessary instead of trusting the truncation.
    z,w=divmod(x,y)
    p,q,r,s,x,y=r,s,p-z*r,q-z*s,y,w
    del w,z,M
    while x.bit_length()>n-m+2 and y.bit_length()>n-t:
        z,w=divmod(x,y)
        p,q,r,s,x,y=r,s,p-z*r,q-z*s,y,w
    t2=x.bit_length()-(n-t)
    V=hg(x,y,t2)
    del x,y
    res=multiply(V,(p,q,r,s))
    if t>=REPORT and time.monotonic()-last>=12:
        stamp('completed subtree',t,'small steps bits %0.1f%%'%(100*pos/bits_target))
        last=time.monotonic()
    return res

def initial(P,N,d):
    global bits_target,pos
    t=d//2
    bits_target=t
    pos=0
    shift=N-(2*t+guard+8)
    assert shift>=0
    a=P>>shift
    b=g.mpz(1)<<(N-shift)
    p,q,r,s=hg(a,b,t+2)
    # p*pi + q -> (positive numerator |q|, positive denominator |p|).
    # Use nonnegative sign for the numerator.
    return ((abs(q),-p if q>=0 else p),(abs(s),-r if s>=0 else r))

def residual(P,N,d,u,v,prec=96):
    z=(u<<N)-P*v
    sc=N-d//2-prec
    assert sc>0 and 0<v<(g.mpz(1)<<sc)
    # absolute error at most 1 in P.
    return int((z-v)>>sc),int((z+v)>>sc)+1

def scaled(u,t,prec=96):
    if t>=prec: return int(u>>(t-prec))
    return int(u)<<(prec-t)

def output(P,N,d,basis,prefix):
    (a,b),(c,e)=basis
    assert abs(a*e-c*b)==1 and a>0 and b>0 and c>0 and e>0
    print('Unimodular basis verified',flush=True)
    for idx, pair in enumerate(basis):
        u,v=pair
        lo,hi=residual(P,N,d,u,v)
        print(idx,'normalized numerator',scaled(u,d//2)/2**96,
            'error',lo/2**96,'bracket',lo,hi,'parities',int(u&1),int(v&1),flush=True)
        if prefix:
            path=Path(prefix+str(idx)+'.bin')
            data=bytearray()
            for w in (u,v):
                raw=w.to_bytes((w.bit_length()+7)//8,'big')
                data+=len(raw).to_bytes(8,'big')
                data+=raw
            path.write_bytes(data)
            stamp(str(path),len(data),'sha256',hashlib.sha256(data).hexdigest())
            del data,raw

def read_basis(prefix):
    def pair(i):
        with open(prefix+str(i)+'.bin','rb') as f:
            def num():
                ln=int.from_bytes(f.read(8),'big')
                a=f.read(ln)
                if not len(a)==ln: raise ValueError("truncated basis")
                return g.mpz.from_bytes(a,'big')
            u,v=num(),num()
            if f.read(1): raise ValueError("trailing data in basis")
            return (u,v)
    return pair(0),pair(1)

def main():
    global BASE,REPORT
    slow_priority()
    d=int(sys.argv[1])
    N=int(sys.argv[2])
    if 'HGCDBASE' in os.environ: BASE=int(os.environ['HGCDBASE'])
    if 'HGCDREPORT' in os.environ: REPORT=int(os.environ['HGCDREPORT'])
    if sys.argv[3]=='pi':
        P,E=g.const_pi(N+2).as_mantissa_exp()
        assert E==-N
    else:
        P=g.mpz.from_bytes(Path(sys.argv[3]).read_bytes(),'big')
    assert P.bit_length()==N+2 and P>>(N-60)==0x3243f6a8885a308d
    stamp('start hgcd',d,N,'base',BASE)
    B=initial(P,N,d)
    stamp('basis computed')
    output(P,N,d,B,sys.argv[4] if len(sys.argv)>4 else '')
    stamp('finish')
if __name__=='__main__':main()

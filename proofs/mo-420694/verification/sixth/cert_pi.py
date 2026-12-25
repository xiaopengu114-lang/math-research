"""Verify |P-pi*2^N|<1 by the Chudnovsky identity, with integer arithmetic.
Calls no MPFR numeric functions and makes no floating-point decisions.
gmpy2 is used only for fast integers; the certificate does not require any
special property of the algorithm that originally produced P.
"""
import os, sys, hashlib
from pathlib import Path
from gmpy2 import mpz, isqrt
from res420 import stamp
from large_pi import slow_priority

A=13591409
B=545140134
D=640320**3
C=D//24
assert 24*C==D and D>1728*2**47

def bs(a,b):
    """Triple P,Q,T for j=a+1,...,b, with r_j=-(6j-5)(2j-1)(6j-1)/(C*j^3).
    P/Q is the product of r_j. T/Q is the sum over i of (A+B*i)
    times the product of r_j up to and including i, starting at a+1.
    """
    if b-a==1:
        p=mpz(-(6*b-5)*(2*b-1)*(6*b-1))
        q=mpz(C*b**3)
        return p,q,p*(A+B*b)
    m=(a+b)//2
    p,q,t=bs(a,m)
    u,v,w=bs(m,b)
    return p*u,q*v,t*v+p*w

def exact(x,y):
    a,r=divmod(x,y)
    if r: raise ArithmeticError('nonintegral block')
    return a

def series(N,parts=12):
    # L=parts*w with 47*L >= N+128.  We check the final tail explicitly.
    w=(N+128+47*parts-1)//(47*parts)
    L=w*parts
    powd=mpz(D)**w
    powc=mpz(C)**w
    pow24=mpz(24)**w
    s=mpz(A)
    last=mpz(1)
    for i in range(parts):
        p,q,t=bs(i*w,(i+1)*w)
        smallq=exact(q,powc)
        del q
        factor=last*pow24
        last=exact(factor*p,smallq)
        del p
        block=exact(factor*t,smallq)
        del smallq,t,factor
        s=s*powd+block
        del block
        stamp('block',i+1,'/',parts,'sum bits',s.bit_length())
    # last = (-1)^L (6L)!/((3L)!(L!)^3). s is the partial sum times D^L.
    # Adjacent unsigned factorial coefficients have ratio < 1728, so
    # consecutive full terms decrease from the outset (B/A < 41).
    # The alternating tail times D^L is bounded by the following t.
    tail=abs(last)*(A+B*(L+1))
    return s,tail,powd**parts,L

def check(N,pi_path,parts=12,produce=False):
    s,err,dn,L=series(N,parts)
    if not (s>err>0 and A>0 and B<41*A and D>1728*42):
        raise ArithmeticError('tail conditions')
    stamp('integer series ready, last index',L)
    # R / 2^(N+32) <= sqrt(10005) < (R+1) / 2^(N+32).
    R=isqrt(mpz(10005)<<(2*N+64))
    stamp('integer square root ready')
    f=dn*426880
    del dn
    z=(R*f)>>32
    del R
    # z <= sqrt(10005)*426880*D^L*2^N < z+(f>>32)+2.
    extra=(f>>32)+2
    del f
    if produce:
        P,r=divmod(z,s)
        if 2*r>s: P+=1
        del r
        stamp('rounded value obtained by integer division')
    else:
        raw=Path(pi_path).read_bytes()
        stamp('input sha256',hashlib.sha256(raw).hexdigest())
        P=mpz.from_bytes(raw,'big')
        del raw
    if not (P.bit_length()==N+2 and P>0): raise ArithmeticError('bad candidate')
    # Equivalent to (P-1)(s+err) < z and z+extra < (P+1)(s-err).
    # It suffices to check the stronger symmetric error bound.
    diff=abs(z-P*s)
    del z
    margin=s-diff-extra-(P+1)*err
    if margin<=0: raise ArithmeticError('pi enclosure failed')
    stamp('proved |P - pi*2^N| < 1. N =',N,'margin bits',margin.bit_length())
    if 2*margin>s+err:
        stamp('stronger enclosure < 1/2 also passed')
    if produce:
        raw=P.to_bytes((N+9)//8,'big')
        with Path(pi_path).open('xb') as dest:
            dest.write(raw)
        stamp('wrote certified value, sha256',hashlib.sha256(raw).hexdigest())
if __name__=='__main__':
    slow_priority()
    n=int(sys.argv[1])
    stamp('Chudnovsky verification starts')
    check(n,sys.argv[2],int(sys.argv[3]) if len(sys.argv)>3 else 12,'--produce' in sys.argv)

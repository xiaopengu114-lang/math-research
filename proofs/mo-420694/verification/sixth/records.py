"""Certify the first sixth bin for sine and cosine (and independently test
the method on the known fifth records).  All decisions use integers.
The only inputs besides pi are two pairs of integers. The method that finds
these pairs need not be trusted. See cert_pi.py for independent verification
of the supplied interval for pi, and verify420694.py for the finite graph.
"""
import sys, hashlib, json
from pathlib import Path
from gmpy2 import mpz
from res420 import stamp
from large_pi import slow_priority
from CFbasis import read_basis

W=1<<112

def require(test,msg):
    if not test: raise ArithmeticError(msg)
def add(a,b): return a[0]+b[0],a[1]+b[1]
def mul(k,a): return (k*a[0],k*a[1]) if k>=0 else (k*a[1],k*a[0])
def norm(a): return max(abs(a[0]),abs(a[1]))
def absrange(a): return (0 if a[0]<=0<=a[1] else min(map(abs,a)),norm(a))
def line(a,b,x,y): return add(mul(a,x),mul(b,y))
def ceildiv(x,y): return -((-x)//y)

def enclose(P,N,d,h,m):
    # With U=2^t, return rational enclosures for y=h/U and x=U(h-m*pi).
    # Each endpoint is stored multiplied by W.
    t=d//2
    require(h>0 and m>0 and N>t+112, 'bad basis or precision')
    z=(h<<N)-P*m
    k=N-t-112
    x=(int((z-m)>>k),int((z+m)>>k)+1)
    if t>=112:
        f=int(h>>(t-112))
        y=(f,f+1)
    else:
        y=(int(h)<<(112-t),)*2
    return dict(y=y,x=x,parity=(int(h&1),int(m&1)))

def enumerate_shells(d,cut,rows,C,verbose=False):
    # Small-integer portion: C is a positive integer.
    t=d//2
    require(d%2==1 and t>=20 and cut+1>2*t+84,'cutoff')
    A,B=rows
    # det of rows in (y,x) is +pi or -pi.  Hence the following
    # bounds cover the whole rectangle 0<y<=C, |x|<=2, since pi>3.
    def bound(row):
        return (C*norm(row['x'])+2*norm(row['y']))//(3*W)
    p,q=bound(B),bound(A)
    hits=[[],[]]
    candidates=[]
    corr=1<<min(2*t,112)
    for a in range(-p,p+1):
        for b in range(-q,q+1):
            if a==b==0: continue
            y=line(a,b,A['y'],B['y'])
            if y[1]<=0 or y[0]>C*W: continue
            x=line(a,b,A['x'],B['x'])
            lo,hi=absrange(x)
            if lo>2*W: continue
            require(y[0]>0 and lo>W>>40,'unresolved orientation or small error')
            # |z| <= 2/U implies |z|*(1-U^-2) <= |sin z| <= |z|.
            # Candidates straddling |x|=2 also satisfy |x|<2.1 for this
            # correction, since 2.1^2/6<1.
            require(hi*10<=21*W,'insufficient residual precision')
            hp=(a*A['parity'][0]+b*B['parity'][0])&1
            mp=(a*A['parity'][1]+b*B['parity'][1])&1
            row=[a,b,y,x,hp,mp]
            candidates.append(row)
            for side in [0,1]:
                if side and (hp,mp)!=(0,1): continue
                # sine uses z=h-m*pi. cosine uses z=(h-m*pi)/2.
                lower=lo*(corr-1)
                upper=hi*corr
                den=W*corr*(1<<side)
                if 2*lower>den and 2*upper*upper<den*den:
                    hits[side].append(row)
                elif 2*upper<den or 2*lower*lower>den*den:
                    pass
                else:
                    raise ArithmeticError(('ambiguous annulus',row,side))
    # An accepted earliest y<C in each list validates the rectangle size.
    if verbose:
        print('rectangle C',C,'bounds',p,q,'candidates',len(candidates),
            'shell hits',*[len(L) for L in hits],flush=True)
    best=[]
    for L in hits:
        if not L: return None
        L.sort(key=lambda a:a[2][0])
        if L[0][2][1]>=C*W: return None
        require(all(L[0][2][1]<v[2][0] for v in L[1:]),'order unresolved')
        best.append(L[0])
    return dict(scale=W,rows=rows,C=C,bounds=[p,q],
        count=len(candidates),counts=list(map(len,hits)),best=best,
        candidates=[v for v in candidates if v[2][0]<=max(w[2][1] for w in best)])

def as_decimal(x,places=18):
    sign='-' if x<0 else ''
    z=abs(x)*(10**places)//W
    a,b=divmod(z,10**places)
    return sign+str(a)+'.'+str(b).zfill(places)

def run(d,N,pi_path,prefix,out,cut):
    stamp('reading integer basis and pi')
    raw=Path(pi_path).read_bytes()
    print('pi sha256',hashlib.sha256(raw).hexdigest(),flush=True)
    P=mpz.from_bytes(raw,'big')
    del raw
    require(P.bit_length()==N+2,'wrong length')
    basis=read_basis(prefix)
    (h,m),(v,w)=basis
    det=h*w-v*m
    require(abs(det)==1,'not a basis')
    stamp('determinant verified',int(det))
    rows=[enclose(P,N,d,*pair) for pair in basis]
    del P
    for row in rows:
        print('y,x,parity',as_decimal(row['y'][0]),
            as_decimal(row['x'][0]),row['parity'],flush=True)
    for e in range(1,21):
        result=enumerate_shells(d,cut,rows,1<<e,True)
        if result: break
    if not result: raise ArithmeticError('rectangle too short')
    result.update(d=d,cut=cut,N=N,det=int(det))
    for side,best in enumerate(result['best']):
        a,b,y,x,_,_=best
        print(['sin','cos'][side], 'vector',(a,b),'y',as_decimal(y[0]),
              'x',as_decimal(x[0]),flush=True)
        u=a*h+b*v
        require(u>0 and u%(1<<side)==0,'parity')
        K=(u>>side)+d
        if d==55: require(K==[823116029,1191892412][side],'fifth-record cross-check')
        raw=K.to_bytes((K.bit_length()+7)//8,'big')
        name=out+('Y' if side else 'X')+'.bin'
        Path(name).write_bytes(raw)
        stamp('wrote',name,'bits',K.bit_length(),'SHA256',hashlib.sha256(raw).hexdigest())
        del raw
    Path(out+'cert.json').write_text(json.dumps(result,indent=2)+'\n',encoding='ascii')
    stamp('all lattice tests passed')

if __name__=='__main__':
    slow_priority()
    d=int(sys.argv[1])
    if d not in [55,823116029]: raise ValueError('supported offsets: 55 or 823116029')
    run(d,int(sys.argv[2]),sys.argv[3],sys.argv[4],sys.argv[5],321 if d==55 else 10**9)

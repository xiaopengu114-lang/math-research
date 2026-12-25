"""Independent certificate path: reconstruct the lattice from two decimal record files.
Inputs: signed-record certificate JSON (compact), verified binary P approximating
2^N*pi, directory of the two decimal files. No continued fractions or original
basis files required. Run cert_pi.py first to certify P; verify420694.py and the
paper supply the only possible selected offset in the range under consideration.
"""
import sys,hashlib,json
from pathlib import Path
from gmpy2 import mpz
from large_pi import slow_priority
from res420 import stamp
from light_check import interval_cert

def test(ok,msg):
    if not ok: raise ArithmeticError(msg)

def verify(cert,pifile,records):
    spec=json.loads(Path(cert).read_text(encoding='ascii'))
    N=spec['N']
    d=spec['d']
    r={55:5,823116029:6}[d]
    t=(d-1)//2
    W=spec['scale']
    test(W==2**112 and N>=2*t+200,'precision')
    (a,b),(c,e)=[tuple(row[:2]) for row in spec['best']]
    det=a*e-b*c
    test(det!=0,'dependent vectors')
    folder=Path(records)
    def h(side):
        filename=folder/f'R{r}-{side}.txt'
        raw=filename.read_bytes()
        test(raw[-1:]==b'\n' and raw[:1]!=b'0' and raw[:-1].isdigit(),'encoding')
        stamp(side,len(raw)-1,'digits, sha256',hashlib.sha256(raw).hexdigest())
        return (mpz(raw,10)-d)*(1 if side=='X' else 2)
    hx=h('X')
    hy=h('Y')
    h0,r0=divmod(e*hx-b*hy,det)
    h1,r1=divmod(a*hy-c*hx,det)
    test(r0==0 and r1==0 and h0>0 and h1>0,'nonintegral reconstruction')
    del hx,hy
    P=mpz.from_bytes(Path(pifile).read_bytes(),'big')
    test(P.bit_length()==N+2,'pi size')
    stamp('inverse map',a,b,c,e,'determinant',det)
    def partner(i,H):
        row=spec['rows'][i]
        # A coarse quotient finds the only possible m. Final residual is
        # certified at full precision so the rounding rule is immaterial.
        n=t+90
        aux=P>>(N-n)
        M=((H<<n)+(aux>>1))//aux
        test(M>0 and [int(H%2),int(M%2)]==row['parity'],'orientation or parity')
        y0,y1=row['y']
        x0,x1=row['x']
        test(y0<<t<=W*H<=y1<<t,'bad y interval')
        Z=(H<<N)-P*M
        test(x0<<(N-t)<=W*(Z-M) and W*(Z+M)<=x1<<(N-t),'bad x interval')
        stamp('verified basis row',i)
        return M
    m0=partner(0,h0)
    m1=partner(1,h1)
    del P
    test(h0*m1-h1*m0==spec['det'] and abs(spec['det'])==1,'determinant')
    stamp('unimodular basis verified from decimal files')
    interval_cert(cert)
    stamp('full decimal reconstruction passed')
if __name__=='__main__':
    slow_priority()
    verify(*sys.argv[1:])

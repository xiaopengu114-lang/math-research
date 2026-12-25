"""Write P = nearest(pi * 2**bits) to an unsigned, big-endian file using MPFR."""
import gmpy2 as g
import sys, os, hashlib
from pathlib import Path
from res420 import stamp

def slow_priority():
    if os.name == "nt":
        import ctypes as c
        cr=c.windll.kernel32.GetCurrentProcess
        cr.restype=c.c_void_p
        c.windll.kernel32.SetPriorityClass(c.c_void_p(cr()), 0x4000)
    else:
        os.nice(5)

def main():
    n = int(sys.argv[1])
    dest = Path(sys.argv[2])
    assert n>=64 and not dest.exists()
    slow_priority()
    print(g.version(),g.mp_version(),g.mpfr_version(),flush=True)
    stamp('starting MPFR pi',n,'binary places')
    with g.context(precision=n+2,round=g.RoundToNearest):
        t=g.const_pi()
        p,e=t.as_mantissa_exp()
        assert e==-n and p.bit_length()==n+2 and t.precision==n+2
        del t
    stamp('computed')
    assert p>>(n-60)==0x3243f6a8885a308d
    b=p.to_bytes((n+9)//8,'big')
    digest=hashlib.sha256(b).hexdigest()
    with dest.open('xb') as f:
        f.write(b)
    stamp(len(b),'bytes, sha256',digest)
if __name__=='__main__':main()

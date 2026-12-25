import sys,ctypes as c, time,os
t0=time.monotonic()
def stamp(*a):
    t=round(time.monotonic()-t0,2)
    if os.name=='nt':
        d=(c.c_uint64*10)()
        d[0]=80
        cr=c.windll.kernel32.GetCurrentProcess
        cr.restype=c.c_void_p
        pm=c.windll.psapi.GetProcessMemoryInfo
        pm.argtypes=[c.c_void_p,c.c_void_p,c.c_uint32]
        ok=pm(cr(),c.byref(d),80)
        status=(c.c_uint64*8)()
        status[0]=64
        c.windll.kernel32.GlobalMemoryStatusEx(c.byref(status))
        if ok:
            print('%8.2fs'%t,*a,'current',d[2]>>20,'peak',d[1]>>20, 'MB, sys free',status[2]>>20,'commit free',status[4]>>20,flush=True)
            return
    print('%8.2fs'%t,*a,flush=True)
if __name__=='__main__':
    import gmpy2 as g
    n=int(sys.argv[1])
    stamp('start',n)
    P,e=g.const_pi(n+2).as_mantissa_exp()
    assert e==-n
    stamp('pi',int(P>>n))
    if 'ld' in sys.argv:
        t=g.mpq(P,g.mpz(1)<<n).limit_denominator(g.mpz(1)<<(n//2))
        stamp('limit',t.numerator.bit_length())

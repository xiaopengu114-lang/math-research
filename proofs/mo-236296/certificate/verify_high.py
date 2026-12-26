"""Integer verification of the self-adjusting walk inequality for 0 < m <= 2/5.
Needs Python >=3.10, NumPy and a GNU-compatible C compiler supporting __int128.
No numerical optimizer or external network access. Run without -O.
"""
import argparse
import os
import shutil
import subprocess
import tempfile
import json
from collections import Counter
from fractions import Fraction
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt
import numpy as np
import ctypes as ct
import sys
from pathlib import Path

D=1<<20
P=1<<24
V=1<<46
G=1<<28
INF=D*16385
I=np.int64

if not __debug__:
    raise RuntimeError("Assertions are required. Run Python without -O.")
ROOT=Path(__file__).resolve().parent

def load_core(path):
    global dll
    dll=ct.CDLL(str(path))
    iv=ct.c_longlong; ip=ct.c_void_p; ii=ct.c_int
    dll.checkstage.argtypes=[ii,iv,iv,ip,ip,iv,iv,iv,ii,ii,ip,ip,ii,ip,ip,ip]
    dll.checkstage.restype=ii
    dll.terminal.argtypes=[ii,iv,ip,ii,iv]
    dll.terminal.restype=iv

def ptr(x):
 assert x.flags.c_contiguous and x.dtype==I
 return x.ctypes.data
def ceil(x):
 return -((-x.numerator)//x.denominator)
def divup(a,b):return -((-a)//b)
def lnub(t):
 assert 1<=t<=2
 r=(t-1)/(t+1)
 return 2*sum(r**(2*j+1)/(2*j+1)for j in range(12))+F(1,10**10)
@lru_cache(maxsize=None)
def shock(n):
 assert n>=8 and n<=256 and 1024%n==0
 u=[(D<<k)//1024*(n+j)//n for k in range(23)for j in range(n)]+[D*8192]
 w=[(P<<40)//((1<<40)+isqrt((z**3<<80)//((2*D)**3)))for z in u]
 y=np.array([0]+u+[INF],dtype=I)
 w=np.array([w[0]]+w+[0],dtype=I)
 return np.r_[y,-y],np.r_[w,w]
@lru_cache(maxsize=None)
def charge(n,upper):
 # charge per node, including an interpolation allowance for the tail
 m=F(upper,D);b=16;t0=F(8,9)
 y=shock(n)[0];half=len(y)//2
 v=[F(int(z),D)for z in y[1:half-1]]
 g=[]
 for q in v:
    r=1+q
    t=F(isqrt((r.numerator<<80)//r.denominator)+1,1<<40)
    L=F(4,9)*(r*t+1+F(3,2)*q)
    if q<=b:
        val=(q*q/4+L)*((1+m/2)/b**3+F(3,16*b*b)+F(7,32*b**3))
    else:
        c=(L-t0)/q**3
        h=1/q-12/q**2+t0/b**3+c
        j=(q.numerator//(q.denominator*b)).bit_length()-1
        ln=j*lnub(F(2))+lnub(q/(b<<j))
        a0=F(3,4)-b/q+96/q**2+t0/(2*b**2)+c*(3*q/2-b)
        a1=(1/q+c)*ln-3*(q-b)/(4*q**2)+t0/(3*b**3)+(q*q/4+L-t0)/(3*q**3)
        val=(1+m/2)*h+F(3,8)*(a0+F(7,4)*a1)
    if q>=b:val+=F(1,16*n*n)
    g.append(ceil(G*val))
 g[-1]=max(g[-1],ceil(G*F(288,1000)))
 return np.array(([g[0]]+g+[g[-1]])*2,dtype=I)

@lru_cache(maxsize=1000)
def xnodes(J,h,h1,k):
 assert 8192<=h<=h1<=2*D and h1*J<=32*D
 r=J*h; t=J*h1
 n=max(1,divup((t-r)*k,h))
 u=np.unique(np.r_[np.arange(J*k+1,dtype=I)*h//k,np.arange(J+1,dtype=I)*h1,r+np.arange(n+1,dtype=I)*(t-r)//n])
 assert len(u)<=1500 and max(np.diff(u))<=D
 return u
def mesh(d):
 K=len(d['tau']); J=d['P'].shape[2]-1
 ns=np.broadcast_to(np.array(d['ns']),K)
 return [xnodes(J,int(h),int(h1),int(n)) for h,h1,n in zip(d['step'],d['step'][1:],ns)]
def curvatures(d):
 # Kplus and Kminus scaled by P
 a=np.diff(d['P'],axis=2)
 h=d['step']
 return (divup(a.max((0,2)).clip(0)*D,h),divup((-a.min((0,2))).clip(0)*D,h))
def losses(d):
 # r_j-u_j(r_j), returned in units G
 J=d['P'].shape[2]-1
 a=d['P']
 f=2*J*P-(a[:,:,:-1]+a[:,:,1:]).sum(axis=2)
 return divup(f*d['step'],2*D*P//G)
def calcA(d):
 return int(losses(d)[:,0].max())
def calcE(d,step=128):
 h=int(d['step'][-1]);J=d['P'].shape[2]-1
 p=np.ascontiguousarray(d['P'][:,-1,:])
 best=max(dll.terminal(J,h,ptr(p),i,step)for i in (0,1))
 L=max(int(x[-1])for x in curvatures(d))
 return best+divup((L+3*P//16)*step*(G//P),4*D)
def stages(d,n=32):
 p=np.ascontiguousarray(d['P'].transpose(1,0,2))
 K=len(d['tau']);J=p.shape[-1]-1
 h=d['step'];m=int(d['m'])
 y,w=shock(n)
 X=mesh(d);R=np.zeros((2,K,len(y)),dtype=I)
 for i in (0,1):
    w1=w-int(d['lambda'][i])
    off=0
    for j,x in enumerate(X):
        b=d['b'][i,off:off+len(x)]
        r=dll.checkstage(J,int(h[j]),int(h[j+1]),ptr(p[j]),ptr(p[j+1]),int(d['tau'][j]),m,int(d['H'][j]),i,len(x),ptr(x),ptr(b),len(y),ptr(y),ptr(w1),ptr(R[i,j]))
        assert not r
        off+=len(x)
 if not m:
    for t in [0,len(y)//2]:
        u=np.maximum(R[:,:,t],R[:,:,t+1])
        R[:,:,t]=u;R[:,:,t+1]=u
 return R
def err_charge(d,R,n):
 # A common stage surcharge in G units, covering continuous shocks
 ap,am=curvatures(d)
 q=(ap[:-1]+am[:-1])*(G//P)
 cur=divup(q,8*n*n)
 m=int(d['m'])
 inf=divup(144*G,4*8192**2)
 z=np.zeros(len(cur),dtype=I)
 floor_cost=np.zeros_like(z)
 if m:
    c=d['b']
    start=np.cumsum([0]+[len(x)for x in mesh(d)[:-1]])
    assert sum(len(x)for x in mesh(d))==c.shape[1]
    maxima=np.maximum.reduceat(abs(c).max(axis=0),start,axis=0)
    B,delta,C=divup(maxima,V//G).T
    floor_cost=divup(C*D,4*m*n*n)
    loss=losses(d).max(axis=0)[:-1]
    lower=G+delta+B+divup(loss*D,d['tau'])+divup(d['H'],V//G)
    c0=np.maximum(R[:,:,1],R[:,:,1+R.shape[2]//2]).max(axis=0).clip(0)
    z=divup((divup(am[:-1]*(G//P),2)+lower+c0)*D,4*m*1024**2)
 return np.maximum(cur,inf)+np.maximum(floor_cost,z)
def abel_cost(R,tau):
 # units G, tau in units D. Inputs K x L
 f=np.maximum(R,0)
 assert int(f.max())<=64*G and int(tau.sum())<=16*D
 a=np.sort(f,axis=0)
 delta=np.empty_like(a);delta[0]=a[0];delta[1:]=np.diff(a,axis=0)
 X=0;Y=-D
 for j,h in enumerate(tau):
    z=np.where(f[j]>=a,h,-h)
    X,Y=np.maximum(X,Y-D),np.maximum(X-D,Y)+z
 save=(np.maximum(X,Y-D)*delta).sum(axis=0)
 return divup(2*(tau@f)-save,2*D)

# Endpoint price fields b,d,c, all in units G.
def premium(y,w,g,coeff,m,n):
 b,d,c=map(int,coeff)
 assert abs(b)<=4*G and abs(d)<=4*G and 0<=c<=4*G
 v=g-((b*w)//P)
 if m==0 or c==d==0:
    assert d==c==0
    return int(max(v))
 assert c*2048>=abs(d) and m>=D//32
 r=d+divup(c*D,m)+divup(c,4*8192**2)
 z=4*n*n
 ans=-(1<<62)
 for a,h in zip(y.tolist(),v.tolist()):
    if a==0:continue
    if abs(a)!=INF:
        h-=(d*D)//a+(c*(z-1)*D*D)//(z*a*a)
    ans=max(ans,h+r)
 return ans
def raw_cost(d,n,R):
 t=d['tau'];y,w=shock(n)
 a=calcA(d);e=calcE(d);s=err_charge(d,R,n)
 h=divup(d['H'],V//G)
 init=a+e+divup(int(t@(h+s)),D)
 cost=charge(n,int(t.min()))
 return init,np.array([abel_cost(g,t)+cost for g in R],dtype=I)
def slope_upper(x,f):
 # Min over supporting slopes. All returned candidates are upper bounds.
 lo=0
 hi=int(f.max())
 u=D-x;v=f*D
 while hi-lo>1:
    a=(hi+lo)//2
    k=np.argmax(v+u*a)
    if u[k]<0:lo=a
    else:hi=a
 return divup(min(int((v+u*b).max())for b in (lo,hi)),D)
def seg_max(u,v,h):
 a=max(u,v)
 if h>abs(u-v):
    a+=F((h-abs(u-v))**2,4*h)
 return a
def tri_max(u,v,w,h,g,f):
 # Vertex values u,v,w; pair terms h=uv, g=uw, f=vw.
 u,v,w,h,g,f=map(int,(u,v,w,h,g,f))
 r=max(seg_max(u,v,h),seg_max(u,w,g),seg_max(v,w,f))
 # theta_v=x, theta_w=y
 a=v-u+h;b=w-u+g;c=f-h-g
 det=4*h*g-c*c
 if det:
    x=F(2*g*a+c*b,det); y=F(2*h*b+c*a,det)
    if x>=0 and y>=0 and x+y<=1:
        r=max(r,u+(a*x+b*y)/2)
 return r
def lambda_bounds(m,n):
 if not m:return 0,P
 # c0 + c1 |omega| - c2 omega^2 <= w <= c3 + c4 omega^2
 # Use the upper price routine directly on +/- w, with lambda=0.
 bases={
  73400: ((2300597,79356),37179,17,245),
  167772: ((5110890,397516),154599,39,236),
  272629: ((7902887,969490),326143,62,228),
  356515: ((9983048,1574816),510162,80,222),
 }
 (d,c),k,low,high=bases[m]
 y,w=shock(n)
 v=w*(G//P)
 z=np.zeros_like(w)
 u=premium(y,z,-v,(0,-d*(G//P),c*(G//P)),m,n)
 t=premium(y,z,v,(0,0,k*(G//P)),m,n)
 assert -u>=low*(G//256) and t<=high*(G//256),(m,-u/G,t/G)
 return low*(P//256),high*(P//256)

MIX=1<<18
def hrepeat(h,d):
 return np.repeat(h,[len(x)for x in mesh(d)])
def aggregate(tau,grids,u):
 ss=0;off=0
 for x,h in zip(grids,tau):
    ss+=int(h)*slope_upper(x,u[off:off+len(x)])
    off+=len(x)
 return divup(ss,D)
def mixededge(base,a,b):
 c,v,q,k=a
 f,u,r,l=b
 dl=u-v
 w=(k-l)*np.sign(dl)+1
 g=(q-r)*np.sign(dl)[:,None]+2
 h=divup(g*abs(dl[:,None]),P).max(axis=0).clip(0)
 return divup(int(w@abs(dl)),P)+aggregate(base['tau'],mesh(base),h)

def combine(basis,terms,xy,coeff,n=32):
 xy=np.array(xy,dtype=I)
 first=basis[terms[0][0]][0]
 tau=first['tau']
 amount=0
 BM=0;U=0;GG=0
 for j,z in terms:
    d,_=basis[j]
    h=divup(d['H'],V//G)
    a=d['b'][:,:,0]
    w=xy-d['lambda']
    amount+=int(z)*(int(d['init'])-int(h@tau)//D)
    s=divup(a*np.sign(w)[:,None],V//G)
    U+=int(z)*(hrepeat(h,d)+divup(s*abs(w[:,None]),P))
    BM+=int(z)*(a//(V//G))
    GG+=int(z)*d['g']
 cost=divup(amount,MIX)
 u=divup(U.max(axis=0).clip(0),MIX)
 cost+=aggregate(tau,mesh(first),u)
 y,w=shock(n)
 coeff=np.array(coeff,dtype=I)
 for i in (0,1):
    cost+=premium(y,w-xy[i],divup(GG[i],MIX),coeff[i],int(first['m']),n)
 return cost,xy,BM//MIX,coeff[:,0]

GOALS=(0,7,16,26,34,40)
def between(t,a,b):
    return bool(((t>=a)&(t<=b)).all())
def small_int(x,a,b):
    assert type(x) is int and a<=x<=b
    return x
def constraints(z,idx):
    tau=z['tau']; h=z['step']; ns=z['ns'];m=int(z['m'].item())
    assert tau.ndim==1 and 1<=len(tau)<=40
    k=len(tau)
    assert m==GOALS[idx]*D//100
    assert between(tau,D//32,4*D) and tau.sum()<=16*D
    assert int(tau.min())*100>=D*GOALS[idx+1] and int(tau.min())*1000<=401*D
    assert h.shape==(k+1,) and between(h,8192,2*D) and min(np.diff(h))>=0
    assert ns.shape==(k,) and between(ns,1,64)
    assert z['P'].ndim==4
    T,s,K,q=z['P'].shape
    assert 1<=T<=500 and s==2 and K==k+1 and 2<=q<=33
    j=q-1
    assert int(h[-1])*j<=32*D
    assert z['lambda'].shape==(T,2) and between(z['lambda'],0,P)
    assert z['H'].shape==(T,k) and between(z['H'],0,32*G)
    p=z['P']
    assert between(p,-P,P) and (p[:,:,:,-1]==P).all()
    assert not (p[:,0,:-1,0]+p[:,1,:-1,0]).any()
    assert all(x.dtype==np.int64 for x in z.values())
    x=mesh(dict(P=p[0],step=h,ns=ns,tau=tau))
    total=sum(len(t)for t in x)
    assert z['B'].shape==(T,2,total,3)
    assert between(z['B'][:,:,:,0],-16*(1<<20),16*(1<<20))
    assert between(z['B'][:,:,:,1],-4*(1<<24),4*(1<<24))
    assert between(z['B'][:,:,:,2],0,4*(1<<28))
    if not m:assert not z['B'][:,:,:,1:].any()
    return T
def unpack(z,r):
    return {'tau':z['tau'],'step':z['step'],'ns':z['ns'],'m':int(z['m'].item()),
            'P':np.ascontiguousarray(z['P'][r]),
            'H':z['H'][r]*(V//G),'lambda':z['lambda'][r],
            'b':np.ascontiguousarray(z['B'][r]*np.array([1<<26,1<<22,1<<18],dtype=I))}
def price_table(d,n):
    table=stages(d,n)
    assert table.max()<=64*G
    d['init'],d['g']=raw_cost(d,n,table)
    assert 0<=d['init']<4096*G and between(d['g'],0,1025*G)
    e=d.copy()
    for key in ['lambda','P','b','g']:e[key]=d[key][::-1]
    return [(d,0),(e,0)]
def boundary(points,faces,lo,hi):
    assert len(points)==len(set(points))
    assert all(lo<=x<=y<=hi for x,y in points)
    cnt=Counter()
    for a,b,c in faces:
        x,y=points[a];r,s=points[b];u,v=points[c]
        assert (r-x)*(v-y)>(s-y)*(u-x)
        for i,j in ((a,b),(b,c),(c,a)):
            if cnt[j,i]:cnt[j,i]-=1
            else:cnt[i,j]+=1
    routes=[[],[],[]]
    for (i,j),n in cnt.items():
        if not n:continue
        assert n==1
        x,y=points[i];u,v=points[j]
        if x==y and u==v:routes[0].append((x,u))
        elif y==v==hi:routes[1].append((u,x))
        else:
            assert x==u==lo
            routes[2].append((v,y))
    for path in routes:
        now=lo
        for l,r in sorted(path):
            assert l==now and l<r
            now=r
        assert now==hi
def chart(basis,obj,n=32):
    base=basis[0][0]
    lo,hi=lambda_bounds(int(base['m']),n)
    pts=[]; vals=[]
    for pos,terms,coeff in obj['vertices']:
        assert len(pos)==2 and len(terms)>0 and len(coeff)==2
        pts.append(tuple(small_int(x,lo,hi)for x in pos))
        assert all(len(w)==3 for w in coeff)
        for w in coeff:
            for a in w:small_int(a,-4*G,4*G)
        for j,k in terms:
            small_int(j,0,len(basis)-1);small_int(k,1,MIX)
        assert sum(k for j,k in terms)==MIX
        vals.append(combine(basis,terms,pos,coeff,n))
    faces=obj['triangles']
    for t in faces:
        assert len(t)==3
        for i in t:small_int(i,0,len(pts)-1)
    boundary(pts,faces,lo,hi)
    @lru_cache(None)
    def one(i,j):
        return mixededge(base,vals[i],vals[j])
    def edge(a,b):return one(min(a,b),max(a,b))
    bounds=[]
    for a,b,c in faces:
        bounds.append(tri_max(vals[a][0],vals[b][0],vals[c][0],edge(a,b),edge(a,c),edge(b,c)))
    worst=max(bounds)
    return dict(bases=len(basis)//2,vertices=len(pts),triangles=len(faces),
                largest_vertex=divup(int(max(v[0]for v in vals))*10**9,G),
                largest_triangle=ceil(Fraction(worst)*10**9/G),
                worst_face=list(faces[bounds.index(worst)]))
def verify(idx,folder,verbose=False):
    folder=Path(folder)
    path=folder/('band%d'%idx)
    with np.load(path.with_suffix('.npz'),allow_pickle=False)as f:
        assert all(f[k].dtype.kind=='i' for k in f)
        z={k:np.ascontiguousarray(f[k],dtype=I)for k in f}
    T=constraints(z,idx)
    basis=[]
    for r in range(T):
        d=unpack(z,r)
        basis+=price_table(d,32)
        if verbose:print('band',idx,'checked',r+1,'of',T,flush=True)
    obj=json.loads(path.with_suffix('.json').read_text('utf8'))
    stats=chart(basis,obj)
    print('band',idx,stats,flush=True)
    return stats

def main():
    cmd=argparse.ArgumentParser(description=__doc__)
    cmd.add_argument('--cc',help='C compiler path (clang or gcc with __int128)')
    cmd.add_argument('--band',choices=range(5),type=int)
    cmd.add_argument('--trap',action='store_true',help='compile with -ftrapv')
    cmd.add_argument('--verbose',action='store_true')
    args=cmd.parse_args()
    cc=args.cc or os.environ.get('CC') or shutil.which('clang') or shutil.which('gcc')
    if not cc:raise RuntimeError('Supply --cc /path/to/clang or gcc.')
    jobs=list(range(5)) if args.band is None else [args.band]
    with tempfile.TemporaryDirectory(prefix='walkcheck_') as td:
        lib=Path(td)/('core.dll' if sys.platform=='win32' else 'core.so')
        flags=['-std=c11','-O3','-shared']
        if sys.platform!='win32':flags.append('-fPIC')
        if args.trap:flags.append('-ftrapv')
        subprocess.run([cc,*flags,str(ROOT/'core.c'),'-o',str(lib)],check=True)
        load_core(lib)
        try:
            peak=0
            for idx in jobs:
                stats=verify(idx,ROOT,args.verbose)
                peak=max(peak,stats['largest_triangle'])
                assert peak<=999000000,('Insufficient bound',idx,peak)
            print('verified',jobs,'maximum upper bound x 10^9',peak)
        finally:
            if sys.platform=='win32':
                import _ctypes
                _ctypes.FreeLibrary(dll._handle)
if __name__=='__main__':main()

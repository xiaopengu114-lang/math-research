"""Convert a pinned Lean 4.34.1 export to compact records, preserving all kernel data."""
import hashlib, sys, struct, io, array, time, os
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent/'prooftools'))
import orjson as js, zstandard
U,UU,UUU,UUUU=(struct.Struct('<'+'I'*i).pack for i in range(1,5))
def st(s):
 b=s.encode('utf8')
 return U(len(b))+b
def seq(ns):
 return U(len(ns))+b''.join(map(U,ns))
def index(source,expected,p):
 assert sys.byteorder=='little'
 bind={'default':0,'implicit':1,'strictImplicit':2,'instImplicit':3}
 names=1;levels=1; exprs=0; size=0
 idx=array.array('I')
 start=time.monotonic()
 digest=hashlib.sha256()
 with open(source,'rb') as fp,zstandard.ZstdDecompressor().stream_reader(fp) as zs, \
   io.BufferedReader(zs,1<<22) as inp, open(p/'exprs','wb',buffering=2<<20) as ef, \
   open(p/'names','wb') as nf,open(p/'levels','wb') as lf,open(p/'decls','wb') as d:
  loads=js.loads; wr=ef.write;put=idx.append; hh=digest.update
  for line in inp:
   hh(line)
   a=loads(line)
   if 'ie' in a:
    if a['ie']!=exprs:raise ValueError(a)
    if 'app' in a:
     v=a['app'];r=b'\x04'+UU(v['fn'],v['arg'])
    elif 'const' in a:
     v=a['const'];r=b'\x03'+U(v['name'])+seq(v['us'])
    elif 'bvar' in a:r=b'\x01'+U(a['bvar'])
    elif 'sort' in a:r=b'\x02'+U(a['sort'])
    elif 'lam' in a or 'forallE' in a:
     lam='lam' in a;v=a['lam'] if lam else a['forallE']
     r=(b'\x05' if lam else b'\x06')+UUU(v['type'],v['body'],v['name'])+bytes([bind[v['binderInfo']]])
    elif 'letE' in a:
     v=a['letE'];r=b'\x07'+UUUU(v['type'],v['value'],v['body'],v['name'])+bytes([v['nondep']])
    elif 'proj' in a:
     v=a['proj'];r=b'\x08'+UUU(v['struct'],v['typeName'],v['idx'])
    elif 'natVal' in a:r=b'\x09'+st(a['natVal'])
    elif 'strVal' in a:r=b'\x0a'+st(a['strVal'])
    else:raise ValueError(a)
    put(size); size+=len(r);wr(r);exprs+=1
    if exprs%5000000==0: print(exprs,round(time.monotonic()-start),flush=True)
   elif 'in' in a:
    if a['in']!=names:raise ValueError(a)
    if 'str' in a:
     v=a['str'];nf.write(b'\x01'+U(v['pre'])+st(v['str']))
    elif 'num' in a:
     v=a['num'];nf.write(b'\x02'+UU(v['pre'],v['i']))
    else:raise ValueError(a)
    names+=1
   elif 'il' in a:
    if a['il']!=levels:raise ValueError(a)
    if 'param' in a:r=b'\x01'+U(a['param'])
    elif 'succ' in a:r=b'\x02'+U(a['succ'])
    elif 'max' in a:r=b'\x03'+UU(*a['max'])
    elif 'imax' in a:r=b'\x04'+UU(*a['imax'])
    else:raise ValueError(a)
    lf.write(r);levels+=1
   elif 'meta' in a:
    if a['meta']['lean']['githash']!='5045d0056413266e57c625dcd7c365b10e377c52':raise ValueError(a)
   else:d.write(line)
 idx.append(size)
 with open(p/'offsets','wb') as f:idx.tofile(f)
 print('digest',digest.hexdigest(),names,levels,exprs,size,flush=True)
 if digest.hexdigest()!=expected:raise RuntimeError('unexpected decompressed export hash')
 (p/'indexed').write_text(digest.hexdigest())
if __name__=='__main__':
 src,expected,dest=sys.argv[1:]
 p=Path(dest);p.mkdir(exist_ok=True)
 index(src,expected,p)


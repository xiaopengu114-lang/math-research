"""Slice dependency DAG, arrange kernel declarations, and split into bounded-size parts."""
from index_export import U, UU, UUU, UUUU, seq, st, js, Path, sys, struct, array, time
import mmap, collections
sys.setrecursionlimit(60000)
def run(p,existing,target,block,out):
 start=time.monotonic()
 out.mkdir(exist_ok=True)
 with open(p/'offsets','rb') as f:
  off=array.array('I')
  off.frombytes(f.read())
 fexpr=open(p/'exprs','rb')
 expr=mmap.mmap(fexpr.fileno(),0,access=mmap.ACCESS_READ)
 unpack=struct.Struct('<I').unpack_from
 def num(bb,i):return unpack(bb,i)[0]
 def u(i):return unpack(expr,i)[0]
 parents=array.array('I',[0]);offsets=array.array('I',[0]);ends=array.array('I',[0]);nb=(p/'names').read_bytes()
 i=0
 while i<len(nb):
  offsets.append(i);parents.append(num(nb,i+1));i+=9+(num(nb,i+5) if nb[i]==1 else 0);ends.append(i)
 def name(k):
  parts=[]
  while k:
   j=offsets[k];parts.append(nb[j+9:ends[k]].decode('utf8') if nb[j]==1 else str(num(nb,j+5)))
   k=parents[k]
  return '.'.join(reversed(parts))
 table={};kinds={};ind={}
 for line in open(p/'decls','rb'):
  a=js.loads(line);kind,v=next(iter(a.items()))
  if kind=='inductive':
   k=v['types'][0]['name']
   for d in v['types']+v['ctors']+v['recs']:ind[d['name']]=k
  else:k=v['name']
  table[k]=v;kinds[k]=kind
 ex=set(Path(existing).read_text(encoding='utf8').splitlines());known=set();tid=None
 for k in table:
  s=name(k)
  if s==target:tid=k
  if s in ex:known.add(k)
 assert tid is not None and tid not in known
 print(len(ex),'base names',len(known),'in common',len(table),'exported decls',flush=True)
 del ex
 state=bytearray(len(off));active=set();order=[]
 def visit(e):
  if state[e]:return
  state[e]=1
  i=off[e];tag=expr[i]
  if tag==3:
   decl(u(i+1))
  elif tag>=4 and tag<=8:
   visit(u(i+1))
   if tag!=8:visit(u(i+5))
   if tag==7:visit(u(i+9))
   if tag==8:decl(u(i+5))
 def decl(k):
  k=ind.get(k,k)
  if k in known or k in active:return
  v=table[k];kind=kinds[k];active.add(k)
  if kind=='inductive':
   if len(v['types'])!=1 or v['types'][0]['numNested']!=0:raise ValueError('unexpected inductive '+name(k))
   for t in v['types']+v['ctors']:visit(t['type'])
  elif kind in ('thm','def','opaque'):
   visit(v['type']);visit(v['value'])
  else:raise ValueError('refuse '+kind+' '+name(k))
  order.append(k);active.remove(k);known.add(k)
 decl(tid)
 print('reachable',len(order),collections.Counter(kinds[k] for k in order),'exprs',state.count(1),'sec',round(time.monotonic()-start),flush=True)
 (out/'order.txt').write_text(''.join(str(k)+' '+name(k)+'\n' for k in order),encoding='utf8')
 del state,known,ind
 levels=(p/'levels').read_bytes()
 # Rebuild the name table with only referenced names in each part.
 level_names=[];a=0
 while a<len(levels):
  if levels[a]==1:level_names.append(num(levels,a+1))
  a+=5 if levels[a]<3 else 9
 mapping=array.array('I',[0])*len(off)
 ids=array.array('I',[0])*len(offsets)
 def startpart():
  nonlocal ne,nn,data,ns
  ne=0;nn=1;ns=bytearray();data=bytearray()
  for k in level_names:nm(k)
 def nm(k):
  nonlocal nn
  if not k:return 0
  if ids[k]:return ids[k]
  prev=nm(parents[k]);j=offsets[k]
  ns.append(nb[j]);ns.extend(U(prev));ns.extend(nb[j+5:ends[k]])
  ids[k]=nn;nn+=1;return nn-1
 def emit(e):
  nonlocal ne
  if mapping[e]:return mapping[e]-1
  i=off[e];t=expr[i];end=off[e+1]
  if t<=2 or t>=9:body=expr[i+1:end]
  elif t==3:body=U(nm(u(i+1)))+expr[i+5:end]
  elif t==4:body=UU(emit(u(i+1)),emit(u(i+5)))
  elif t in (5,6):body=UUU(emit(u(i+1)),emit(u(i+5)),nm(u(i+9)))+expr[i+13:end]
  elif t==7:body=UUUU(emit(u(i+1)),emit(u(i+5)),emit(u(i+9)),nm(u(i+13)))+expr[i+17:end]
  elif t==8:body=UUU(emit(u(i+1)),nm(u(i+5)),u(i+9))
  else:raise ValueError(t)
  data.append(t);data.extend(body);ne+=1;mapping[e]=ne;return ne-1
 def head(v):return U(nm(v['name']))+seq([nm(x) for x in v['levelParams']])+U(emit(v['type']))
 def emitdecl(k):
  kind=kinds[k];v=table[k]
  if kind=='inductive':
   t=v['types'][0];assert not t['isUnsafe']
   body=b'\x0e'+head(t)+UU(t['numParams'],len(v['ctors']))+b''.join(UU(nm(c['name']),emit(c['type'])) for c in v['ctors'])
  else:
   h=head(v)+U(emit(v['value']))
   assert v.get('all',[k])==[k] and not v.get('isUnsafe',False) and v.get('safety','safe')=='safe'
   if kind=='def':
    hint=v['hints'];body=b'\x0c'+h+(b'\x00' if hint=='opaque' else b'\x01' if hint=='abbrev' else b'\x02'+U(hint['regular']))
   elif kind=='thm':body=b'\x0b'+h
   elif kind=='opaque':body=b'\x0d'+h
   else:raise ValueError(kind)
  data.extend(body)
 ne=0;nn=1;ns=None;data=None
 startpart()
 part=0;prev=0
 for di,k in enumerate(order,1):
  emitdecl(k)
  if ne>=block or di==len(order):
   part+=1
   with open(out/('part%03d.bin'%part),'wb') as f:
    f.write(UUUU(nn,ne,di-prev,len(ns)));f.write(ns);f.write(U(len(levels)))
    ll=bytearray(levels);a=0
    while a<len(ll):
     if ll[a]==1:ll[a+1:a+5]=U(nm(num(levels,a+1)))
     a+=5 if ll[a]<3 else 9
    f.write(ll);f.write(data)
   print(part,nn,ne,di-prev,di,name(k)[:80],round(time.monotonic()-start),flush=True)
   prev=di
   if di<len(order):
    mapping=array.array('I',[0])*len(off);ids=array.array('I',[0])*len(offsets);startpart()
 (out/'count').write_text(str(part))
if __name__=='__main__':
 p,env,target,block,out=sys.argv[1:]
 run(Path(p),env,target,int(block),Path(out))


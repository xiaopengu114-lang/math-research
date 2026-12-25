// The MIT solution is a byte-for-byte prefix. Only append genuinely new objects.
// Pass 1: find exactly which Name, Level and Expr nodes of the local export
// already occur in the upstream solution. The dictionaries use full keys.
'use strict';
const fs=require('node:fs'), crypto=require('node:crypto'),assert=require('node:assert/strict');
const local='local.ndjson', base='ExponentialPowers.solution.ndjson';
const cert='d8e2fd36bc8c5c7c614774a4962ec98801169bc0f10c1a8c0ba985288e228c98';
const upstream='OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled';
const propName='OAI.NumberTheory.Transcendence.Exponential.ExpOverLog';
const theorems = {
  "injective": "injective_of_expOverLog",
  "independent": "independent_of_expOverLog",
  "independent_qbar": "independent_qbar_of_expOverLog",
  "quotient_transcendental": "quotient_of_expOverLog",
  "step_R2_H2": "step_of_expOverLog",
  "rational_exp": "rational_exp_independent"
};
const localNamesToOut = new Map(Object.entries(theorems).map(([out,src])=>['MO401719.'+src,out]));
const allowed=['Classical.choice','Quot.sound','propext'];
function lines(file,fn){
 const fd=fs.openSync(file,'r'),h=crypto.createHash('sha256');
 const b=Buffer.alloc(2**21); let tail='',r;
 const dec=new (require('node:string_decoder').StringDecoder)('utf8');
 while((r=fs.readSync(fd,b))>0){
   const buf=b.subarray(0,r);h.update(buf);
   let s=tail+dec.write(buf);let i=0,j;
   while((j=s.indexOf('\n',i))>=0){let l=s.slice(i,j);i=j+1;if(l.length)fn(l)}
   tail=s.slice(i)
 }
 tail+=dec.end(); if(tail.trim())fn(tail);fs.closeSync(fd);return h.digest('hex')
}
function decls(x){return x.inductive?[...x.inductive.types,...x.inductive.ctors,...x.inductive.recs]:Object.values(x)}
function mapN(x,n){let u=x.str||x.num;u.pre=n(u.pre)}
function mapL(x,n,l){if('param'in x)x.param=n(x.param);else if('succ'in x)x.succ=l(x.succ);else if(x.max)x.max=x.max.map(l);else if(x.imax)x.imax=x.imax.map(l);else throw Error('bad level')}
function mapE(x,n,l,e){
 let v;if(v=x.app){v.fn=e(v.fn);v.arg=e(v.arg)}
 else if(v=x.const){v.name=n(v.name);v.us=v.us.map(l)}
 else if(v=x.lam||x.forallE||x.letE){v.type=e(v.type);v.body=e(v.body);v.name=n(v.name);if(x.letE)v.value=e(v.value)}
 else if(v=x.proj){v.typeName=n(v.typeName);v.struct=e(v.struct)}
 else if('sort'in x)x.sort=l(x.sort)
 else if(!('natVal'in x||'strVal'in x||'bvar'in x))throw Error('bad expr '+JSON.stringify(x))
}
function mapD(x,n,e){
 for(let d of decls(x)){d.name=n(d.name);d.type=e(d.type);d.levelParams=d.levelParams.map(n);
 if(d.value!=null)d.value=e(d.value);
 if(d.induct!=null)d.induct=n(d.induct);
 if(d.all)d.all=d.all.map(n);if(d.ctors)d.ctors=d.ctors.map(n);
 if(d.rules)for(let r of d.rules){r.ctor=n(r.ctor);r.rhs=e(r.rhs)}}
}
function nk(x){return x.str?x.str.pre+':'+x.str.str:x.num.pre+'#'+x.num.i}
function lk(x){return x.max?'m'+x.max:x.imax?'i'+x.imax:'succ'in x?'s'+x.succ:'p'+x.param}
function ek(x){
 let v;
 if(v=x.app)return v.fn*40000000+v.arg;
 if(v=x.const)return 'c'+v.name+':'+v.us;
 if(v=x.lam||x.forallE||x.letE)return (x.lam?'l':x.forallE?'f':'e')+v.name+':'+v.type+':'+v.body+':'+(v.binderInfo??v.value+':'+v.nondep);
 if(v=x.proj)return 'p'+v.typeName+':'+v.idx+':'+v.struct;
 if('sort'in x)return 'u'+x.sort;
 if('bvar'in x)return 'b'+x.bvar;
 if('natVal'in x)return 'n'+x.natVal;
 if('strVal'in x)return 's'+x.strVal;
 throw Error('unexpected expr');
}
function path(x,p){let s=x.str?x.str.str:String(x.num.i);return p?p+'.'+s:s}
function index(){
 let lm=[new Map(),new Map(),new Map()],hits=[[],[],[]],localNames=[''];
 const lh=lines(local,s=>{let x=JSON.parse(s);if('in'in x){lm[0].set(nk(x),x.in);localNames[x.in]=path(x,localNames[(x.str||x.num).pre])}
 else if(x.il!=null)lm[1].set(lk(x),x.il);else if(x.ie!=null)lm[2].set(ek(x),x.ie)});
 console.log('local counts',lm.map(m=>m.size));
 let names=new Int32Array(3000000),levs=new Int32Array(500000),exprs=new Int32Array(40000000);
 names[0]=levs[0]=1;hits[0][0]=hits[1][0]=0;
 let n=i=>names[i]-1,l=i=>levs[i]-1,e=i=>exprs[i]-1;
 let nn=0,nl=0,ne=-1,found={},ax=[],target=-1,goal=null,ref=-1;
 let top=[''],prefix=upstream.split('.');let trail=[0];
 let bh=lines(base,s=>{
   let x=JSON.parse(s),i,j;
   if(x.ie!=null){
     i=x.ie; if(i!==++ne||i>=exprs.length)throw Error('expr order');
     if(x.app&&(!exprs[x.app.fn]||!exprs[x.app.arg]))return;
     if(x.const&&x.const.name===target&&x.const.us.length===0)ref=i;
     if(x.const&&!names[x.const.name])return;
     mapE(x,n,l,e);
     if(x.app&&(x.app.fn<0||x.app.arg<0))return;
     j=lm[2].get(ek(x));if(j!=null){exprs[i]=j+1;hits[2][j]=i}
   }else if(x.in!=null){
     i=x.in; if(i!==++nn||i>=names.length)throw Error('name order');
     if(x.str&&trail.length<=prefix.length&&x.str.pre===trail[trail.length-1]&&x.str.str===prefix[trail.length-1]){trail.push(i);if(trail.length===prefix.length+1)target=i}
     mapN(x,n);j=lm[0].get(nk(x));if(j!=null){names[i]=j+1;hits[0][j]=i}
   }else if(x.il!=null){
     i=x.il;if(i!==++nl||i>=levs.length)throw Error('level order');
     mapL(x,n,l);j=lm[1].get(lk(x));if(j!=null){levs[i]=j+1;hits[1][j]=i}
   }else if(!x.meta){
     for(let d of decls(x)){
       let nm=n(d.name);if(nm>=0)found[nm]=[Object.keys(x)[0],d.type,d.value??null];
       if(x.axiom)ax.push(localNames[nm]);
       if(d.name===target&&x.thm)goal=d;
     }
   }
 });
 assert.equal(bh,cert);assert.deepEqual(ax.sort(),allowed);assert(goal&&goal.name===target&&goal.levelParams.length===0);
 assert(ref>0&&target===912296&&goal.value===27028050);
 assert.equal(ref,27037019);
 console.log('upstream verified SHA256',bh,'axioms',ax,'ExpOverLog',goal,'counts',nn,nl,ne);
 fs.writeFileSync('index.json',JSON.stringify({lh,bh,hits,found,nn,nl,ne,target,goal,ref}))
}
if(process.argv[2]==='index')index();
function prune(nn,nl,ne,outs){
 const ext=[],needN=new Set(outs),needE=new Set(),needL=new Set(),needD=new Set(outs);
 const n=i=>(needN.add(i),i),l=i=>(needL.add(i),i),e=i=>(needE.add(i),i);
 const keep=[];
 lines('extension.ndjson',s=>ext.push(JSON.parse(s)));
 for(let i=ext.length-1;i>=0;i--){
   let x=ext[i];
   if(x.in!=null){if(!needN.has(x.in))continue;mapN(x,n)}
   else if(x.il!=null){if(!needL.has(x.il))continue;mapL(x,n,l)}
   else if(x.ie!=null){if(!needE.has(x.ie))continue;
     if(x.const)needD.add(x.const.name);if(x.proj)needD.add(x.proj.typeName);
     mapE(x,n,l,e)}
   else {if(!decls(x).some(d=>needD.has(d.name)))continue; mapD(x,n,e)}
   keep.push(x)
 }
 let cnt=[nn,nl,ne],r=[new Map(),new Map(),new Map()];
 function cv(j,h){return i=>{if(i<=h)return i;let m=r[j].get(i);assert(m!=null,'bad remap '+i);return m}}
 let f=cv(0,nn),g=cv(1,nl),h=cv(2,ne),dc=0,kept={};
 const srcNames=JSON.parse(fs.readFileSync('names.json'));
 let stream='';
 for(let x of keep.reverse()){
   if(x.in!=null){mapN(x,f);r[0].set(x.in,++cnt[0]);x.in=cnt[0]}
   else if(x.il!=null){mapL(x,f,g);r[1].set(x.il,++cnt[1]);x.il=cnt[1]}
   else if(x.ie!=null){mapE(x,f,g,h);r[2].set(x.ie,++cnt[2]);x.ie=cnt[2]}
   else {dc++;for(let d of decls(x))kept[f(d.name)]=srcNames[d.name]; mapD(x,f,h)}
   stream+=JSON.stringify(x)+'\n'
 }
 fs.writeFileSync('proof-tail.ndjson',stream);fs.writeFileSync('kept.json',JSON.stringify(kept,null,1));console.log({dc,cnt,len:stream.length})
}

const witnesses=['MO401719.logField_spec','MO401719.expOverLog_spec'];
function join() {
 const {lh,bh,hits,found,nn,nl,ne,target,goal,ref}=JSON.parse(fs.readFileSync('index.json'));
 assert.equal(bh,cert);
 assert.equal(goal.name,target);assert.deepEqual(goal.levelParams,[]);
 assert.equal(target,912296); assert.equal(ref,27037019);
 const counts=[nn,nl,ne],known=[''],z=hits;
 const fd=fs.openSync('extension.ndjson','w'),newDecls=[];
 let stream='';
 function emit(x){
   stream+=JSON.stringify(x)+'\n';
   if(stream.length>1024*1024){fs.writeSync(fd,stream);stream=''}
 }
 const n=i=>z[0][i],l=i=>z[1][i],e=i=>z[2][i];
 const binders=new Map(),baseDecls=new Set(),rep=[],functions=new Map();
 const consts=new Map(),outs=[];
 let ns,prop;
 const hash=lines(local,s=>{
   const x=JSON.parse(s); if(x.meta)return;
   if(x.in!=null){
     const i=x.in;known[i]=path(x,known[(x.str||x.num).pre]);
     if(known[i]==='MO401719')ns=i;
     if(known[i]===propName)prop=i;
     if(hits[0][i]!=null)return;
     mapN(x,n);x.in=z[0][i]=++counts[0];emit(x);return
   }
   if(x.il!=null){
     const i=x.il;if(hits[1][i]!=null)return;
     mapL(x,n,l);x.il=z[1][i]=++counts[1];emit(x);return
   }
   if(x.ie!=null){
     const i=x.ie;if(x.forallE)binders.set(i,{...x.forallE});
     if(hits[2][i]!=null)return;
     mapE(x,n,l,e);x.ie=z[2][i]=++counts[2];
     if(x.const&&!x.const.us.length)consts.set(x.const.name,x.ie);
     emit(x);return
   }
   const ds=decls(x),d=ds[0],i=d.name;
   if(found[i]){
     assert(ds.every(v=>found[v.name]),known[i]);
     if(x.axiom)rep.push(known[i]);
     baseDecls.add(i);return
   }
   assert(!x.axiom&&!x.quot&&!ds.some(v=>found[v.name]),known[i]);
   if(witnesses.includes(known[i])){assert(x.thm);outs.push(n(i))}
   if(localNamesToOut.has(known[i])){
     assert(x.thm&&d.levelParams.length===0);
     const first=binders.get(d.type);
     assert(first&&e(first.type)===goal.type,'input does not exactly match the MIT theorem');
     functions.set(known[i],{name:n(i),body:e(first.body)})
   }
   for(const a of ds)newDecls.push([n(a.name),known[a.name]]);
   mapD(x,n,e);emit(x)
 });
 assert.equal(hash,lh);assert.deepEqual(rep.sort(),allowed);
 assert.equal(outs.length,witnesses.length);assert(ns&&prop&&found[prop]); assert.equal(functions.size,localNamesToOut.size);
 for (const [src,label] of localNamesToOut){
   const {name,body}=functions.get(src);
   const out=++counts[0];
   emit({in:out,str:{pre:n(ns),str:label}});
   let fn=consts.get(name);
   if(fn==null){fn=++counts[2];emit({const:{name,us:[]},ie:fn})}
   const val=++counts[2];emit({app:{arg:ref,fn},ie:val});
   emit({thm:{all:[out],levelParams:[],name:out,type:body,value:val}});
   outs.push(out);newDecls.push([out,'MO401719.'+label])
 }
 fs.writeSync(fd,stream);fs.closeSync(fd);
 console.log('Shared declarations',baseDecls.size,'Roots',outs.length,'New names before pruning',newDecls.length);
 fs.writeFileSync('names.json',JSON.stringify(Object.fromEntries(newDecls),null,1));
 prune(nn,nl,ne,outs);
 const dest=fs.openSync('joint.ndjson','w');
 for(const source of [base,'proof-tail.ndjson']){
   const input=fs.openSync(source,'r'),buf=Buffer.alloc(1<<22),h=crypto.createHash('sha256');
   let k;
   while((k=fs.readSync(input,buf))>0){
      h.update(buf.subarray(0,k));assert.equal(fs.writeSync(dest,buf,0,k),k)
   }
   if(source===base)assert.equal(h.digest('hex'),cert);
   fs.closeSync(input)
 }
 fs.closeSync(dest)
}
if(process.argv[2]==='join')join();
// Check exact expressions, not their pretty-printed output. Independent kernel checks
// are still required. This stage only establishes what was linked and under what name.
function audit(){
 const {hits,lh,nn,nl,ne,target,bh,goal,ref,found}=JSON.parse(fs.readFileSync('index.json'));
 assert.equal(bh,cert);
 const [ns,ls,es]=hits;
 const n=i=>ns[i]??-1,l=i=>ls[i]??-1,e=i=>es[i]??-1;
 const names=new Map(),levels=new Map(),exprs=new Map(),declared=new Map(),nodes=new Map();
 const theoremSet=new Set();
 let count=0;
 lines('proof-tail.ndjson',s=>{
   const x=JSON.parse(s);
   if(x.in!=null){assert(x.in>nn);names.set(nk(x),x.in)}
   else if(x.il!=null){assert(x.il>nl);levels.set(lk(x),x.il)}
   else if(x.ie!=null){assert(x.ie>ne);exprs.set(ek(x),x.ie);nodes.set(x.ie,x)}
   else{assert(!x.axiom&&!x.quot);
     for(let d of decls(x)){assert(!declared.has(d.name));declared.set(d.name,d)}
     if(x.thm)theoremSet.add(x.thm.name); count++}
 });
 const ratio='OMA.S_mo_401719.L';
 const exactDefinitions=[
   "Real.exp",
   "Real.log",
   "Complex.exp",
   "Complex.ofReal",
   "IsAlgebraic",
   "Transcendental",
   "LinearIndependent",
   "Nat.divisors",
   "ArithmeticFunction",
   "Rat.cast",
   "Function.Injective"
 ];
 const same=new Set();
 const shared=[...exactDefinitions,'harmonic','ArithmeticFunction.sigma','OAI.NumberTheory.Transcendence.qbar',
    'OAI.NumberTheory.Transcendence.logField',propName];
 const expected=new Set(['MO401719',ratio,...shared,...witnesses,...localNamesToOut.keys()]);
 const localNames=[''];const ids={},types={};
 const hash=lines(local,s=>{
   const x=JSON.parse(s);
   if(x.in!=null){
     const i=x.in,name=localNames[i]=path(x,localNames[(x.str||x.num).pre]);
     if(expected.has(name))ids[name]=i;
     if(n(i)<0){mapN(x,n);ns[i]=names.get(nk(x))}
   }else if(x.il!=null){
     if(l(x.il)<0){mapL(x,n,l);ls[x.il]=levels.get(lk(x))}
   }else if(x.ie!=null){
     const i=x.ie;
     if(e(i)<0){mapE(x,n,l,e);if(!(x.app&&(x.app.fn<0||x.app.arg<0)))es[i]=exprs.get(ek(x))}
   }else if(!x.meta)for(const d of decls(x)){
     const key=localNames[d.name];if(!expected.has(key))continue;
     if(shared.includes(key)){
       const v=found[d.name]; assert(v&&v[0]==='def',key);
       if(key===propName||key==='OAI.NumberTheory.Transcendence.logField'){
         console.log('The upstream definition of',key,'is used. See the checked equality witness below.');
       } else {
         assert.equal(e(d.type),v[1],key);assert.equal(e(d.value),v[2],key);
         same.add(key);console.log('Identical definition (type and body):',key)
       }
       continue
     }
     const q=declared.get(n(d.name));assert(q,key);assert.equal(q.type,e(d.type),key);
     if(key===ratio){assert.equal(q.value,e(d.value));console.log('Exact type and body match:',key,q.value)}
     else {assert(theoremSet.has(q.name));assert.equal(q.value,e(d.value),'proof body mismatch '+key)}
     types[key]=e(d.type)
   }
 });
 assert.equal(hash,lh);
 assert.equal(target,912296);assert.equal(ref,27037019);assert.equal(goal.value,27028050);
 assert.equal(n(ids[propName]),146234);
 for(const key of [...exactDefinitions,'harmonic','ArithmeticFunction.sigma','OAI.NumberTheory.Transcendence.qbar'])assert(same.has(key),key);
 for(const name of witnesses){
   assert(theoremSet.has(n(ids[name]))&&types[name]>0);
   console.log('Included rfl witness for kernel verification:',name)
 }
 for(const [src,label] of localNamesToOut){
   const p=nodes.get(types[src]).forallE;
   assert(p);assert.equal(p.type,goal.type);
   const key=names.get(n(ids.MO401719)+':'+label);
   const result=declared.get(key);
   assert(theoremSet.has(key)&&result);
   assert.equal(result.type,p.body);
   assert.deepEqual(result.levelParams,[]);
   const applied=nodes.get(result.value).app;
   assert.deepEqual(nodes.get(applied.fn).const,{name:n(ids[src]),us:[]});
   assert.equal(applied.arg,ref);
   console.log('Exact conclusion match: MO401719.'+label,'=',src,'applied to',upstream,'type',p.body)
 }
 console.log('Checked',count,'appended declarations, no new axioms.')
}
if(process.argv[2]==='audit')audit();

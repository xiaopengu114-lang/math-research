// Stream the exact export and count its declaration records and individual constants.
// This is an inventory. It does not perform kernel type checking.
'use strict';
const fs=require('node:fs'), path=require('node:path');
const {createHash}=require('node:crypto'), assert=require('node:assert/strict');
const {StringDecoder}=require('node:string_decoder');
const file=process.argv[2] || path.join(__dirname,'joint.ndjson');
const counts={}, compounds={types:0,ctors:0,recs:0}, seen=new Set();
const names=new Map(), axioms=[], results=[];
const roots=new Set(["MO401719.injective","MO401719.independent","MO401719.independent_qbar","MO401719.quotient_transcendental","MO401719.step_R2_H2","MO401719.rational_exp"]);
let groups=0,constants=0, meta, targetRef, term;
let assembly=-1;
function line(s){
  if(!s)return;
  if(s.startsWith('{"in":')){
    const x=JSON.parse(s), v=x.str||x.num;
    const pre=v.pre?names.get(v.pre):'';
    if(pre!=null){
      const name=(pre?pre+'.':'')+String(v.str??v.i);
      if(/^(OAI|MO401719|propext|Classical|Quot)(\.|$)/.test(name))names.set(x.in,name);
      if(name==='OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled') assembly=x.in;
    }
    return;
  }
  if(s.startsWith('{"meta":')){meta=JSON.parse(s).meta;return}
  if(s.startsWith('{"const":')&&s.includes('"name":912296,')) {
    const c=JSON.parse(s); if(!c.const.us.length)targetRef=c.ie;
  }
  if(!/^\{"(axiom|def|inductive|opaque|quot|thm)":/.test(s))return;
  const dec=JSON.parse(s), k=Object.keys(dec)[0],d=dec[k];
  groups++; counts[k]=(counts[k]||0)+1;
  const items=k==='inductive'?[...d.types,...d.ctors,...d.recs]:[d];
  if(k==='inductive') for(const category of Object.keys(compounds)) compounds[category]+=d[category].length;
  for(const item of items){
    assert(!seen.has(item.name),'Duplicate name id '+item.name); seen.add(item.name);
    constants++;
    if(k==='axiom')axioms.push(names.get(item.name));
    if(k==='thm' && item.name===assembly) term=item.value;
    if(k==='thm' && roots.has(names.get(item.name))) results.push(names.get(item.name));
  }
}
const fd=fs.openSync(file,'r'), buffer=Buffer.alloc(1<<21);
const decoder=new StringDecoder('utf8'), hash=createHash('sha256');
let rem='', k;
while((k=fs.readSync(fd,buffer))>0){
  const bytes=buffer.subarray(0,k);hash.update(bytes);
  const s=rem+decoder.write(bytes);let pos=0,end;
  while((end=s.indexOf('\n',pos))>=0){line(s.slice(pos,end));pos=end+1}
  rem=s.slice(pos);
}
line(rem+decoder.end());fs.closeSync(fd);
assert.equal(hash.digest('hex'),'d13713307d77cdc5b13a891a02e5428785f1dcdb368b3149e55144c72966d7f9');
console.log('Lean export metadata',meta);
console.log('Declaration records',groups,counts);
console.log('Contents of inductive blocks',compounds);
console.log('Distinct declared constants',constants);
console.log('Axioms',axioms.sort());
console.log('Final theorems',results);
assert.deepEqual(axioms,['Classical.choice','Quot.sound','propext']);
assert.deepEqual(results.sort(),[...roots].sort());
assert.equal(assembly,912296);assert.equal(term,27028050);assert.equal(targetRef,27037019);
assert.equal(constants,groups-counts.inductive+compounds.types+compounds.ctors+compounds.recs);
const records=groups-counts.quot;
assert.equal(records,137843);
assert.equal(constants,142486);
console.log('con-leche count (declaration records other than quot):',records);
console.log('Nanoda count (including quot and expanding inductive blocks):',constants);

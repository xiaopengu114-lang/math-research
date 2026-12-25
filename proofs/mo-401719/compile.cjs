// Run under an environment containing the pinned Mathlib (e.g. lake env node ...).
// node compile.cjs NEW_DIRECTORY /path/to/lean4export [/path/to/lean]
'use strict';
const fs=require('node:fs'), path=require('node:path');
const {spawnSync}=require('node:child_process'), assert=require('node:assert/strict');
const {createHash}=require('node:crypto');
if (process.argv.length < 4 || process.argv.length > 5)
  throw Error('Supply a new directory, the lean4export binary, and optionally the lean binary');
const dir=path.resolve(process.argv[2]), exporter=path.resolve(process.argv[3]);
const lean=process.argv[4]? path.resolve(process.argv[4]) : 'lean';
const imports=(process.env.LEAN_PATH||'').split(path.delimiter).filter(Boolean).map(p=>path.resolve(p));
const env={...process.env,LEAN_PATH:[dir,...imports].join(path.delimiter)};
fs.mkdirSync(dir);
const mods=['ExpInput','MO401719','Audit'];
for(const m of [...mods,'Replay'])
  fs.copyFileSync(path.join(__dirname,m+'.lean'),path.join(dir,m+'.lean'));
function run(cmd,args,stdout='inherit') {
  console.log('Running',path.basename(cmd),args.join(' '));
  const out=spawnSync(cmd,args,{cwd:dir,env,stdio:['ignore',stdout,'inherit']});
  if(out.error) throw out.error;
  assert.equal(out.status,0,'Failed to run '+path.basename(cmd));
}
run(lean,['--version']);
for(const m of mods) run(lean,['-j','4','-R','.','-o',m+'.olean',m+'.lean']);
run(lean,['-j','3','--run','Replay.lean']);
const local=path.join(dir,'local.ndjson');
const fd=fs.openSync(local,'wx');
try { run(exporter, 'MO401719 -- Quot Quot.mk Quot.lift Quot.ind MO401719.injective_of_expOverLog MO401719.independent_of_expOverLog MO401719.independent_qbar_of_expOverLog MO401719.quotient_of_expOverLog MO401719.step_of_expOverLog MO401719.rational_exp_independent MO401719.logField_spec MO401719.expOverLog_spec propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'.split(' '),fd); }
finally { fs.closeSync(fd); }
const hash=createHash('sha256');
for(const b of [local]){
 const f=fs.openSync(b,'r'), buf=Buffer.alloc(1<<20);
 let k;while((k=fs.readSync(f,buf))>0) hash.update(buf.subarray(0,k));
 fs.closeSync(f);
}
const digest=hash.digest('hex');
console.log('local.ndjson SHA-256',digest);
if(digest==='55487085495e74886bda7d89830f49715fce6a86bbcb2079ec0b34fc8cf40126') console.log('Identical to the distributed local export.');
else console.log('Different local export. Re-run linking and both kernel checks before using it.');

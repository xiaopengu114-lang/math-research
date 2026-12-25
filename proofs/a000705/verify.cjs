// Run with Node 24 or newer. Offline, no dependencies and no network.
// Example: node verify.cjs path/to/nanoda_bin.exe
'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const {spawnSync}=require('node:child_process');
const assert=require('node:assert/strict');
const file=path.join(__dirname,'joint.ndjson');
const cert='c6f576896a96c802a19c76ddf4357753ec233faff2b315e798f239bd3f0dcc53';
const expected='37c5505a2125cdfbda239e94ba7c4c6604219bb314ec00eca1936a485a638a3d';
const prefix=1426326755;
const bin=process.argv[2] ? path.resolve(process.argv[2]) : 'nanoda_bin';
const sum=crypto.createHash('sha256'),origin=crypto.createHash('sha256');
const fd=fs.openSync(file,'r'),buf=Buffer.alloc(1<<22);let bytes=0,k;
while((k=fs.readSync(fd,buf))>0){
  if(bytes<prefix)origin.update(buf.subarray(0,Math.min(prefix-bytes,k)));
  sum.update(buf.subarray(0,k));bytes+=k
}
fs.closeSync(fd);
assert.equal(origin.digest('hex'),cert,'Unexpected upstream proof');
assert.equal(sum.digest('hex'),expected,'Unexpected combined proof');
console.log('Checked upstream proof and combined SHA-256. Checking proof terms...');
const config=JSON.parse(fs.readFileSync(path.join(__dirname,'check.json'),'utf8'));
assert.equal(config.export_file_path,'joint.ndjson');
assert.deepEqual(config.permitted_axioms,['propext','Classical.choice','Quot.sound']);
assert.equal(config.unpermitted_axiom_hard_error,true);
assert(!config.unsafe_permit_all_axioms);
const res=spawnSync(bin,['check.json'],{cwd:__dirname,encoding:'utf8',maxBuffer:2**25});
if(res.error)throw res.error;
process.stdout.write(res.stdout);process.stderr.write(res.stderr);
assert.equal(res.status,0);
assert((res.stdout + res.stderr).includes('A000705.fromOAI'));
console.log('Verified A000705.fromOAI.');

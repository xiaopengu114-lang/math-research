// Run with Node.js >= 24. No network calls.
// node verify.cjs path/to/nanoda_bin.exe
'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const {spawnSync}=require('node:child_process'),assert=require('node:assert/strict');
const {createHash}=crypto;
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const file=path.join(__dirname,'joint.ndjson');
const prefix=920430309;
const bin=process.argv[2] ? path.resolve(process.argv[2]) : 'nanoda_bin';
const sum=createHash('sha256'),origin=createHash('sha256');
const fd=fs.openSync(file,'r'),buf=Buffer.alloc(1<<22);
const ext=fs.readFileSync(path.join(__dirname,'proof-tail.ndjson'));
assert.equal(sha(ext),'231331b650fc316871bede2bfcfe5997d25b7fd0044e3e73d8845a1fbc831acc','Unexpected proof tail');
assert.equal(fs.fstatSync(fd).size,prefix+ext.length,'Unexpected file size');
let bytes=0,k;
while((k=fs.readSync(fd,buf))>0) {
  if(bytes<prefix)origin.update(buf.subarray(0,Math.min(prefix-bytes,k)));
  sum.update(buf.subarray(0,k));bytes+=k;
}
const actualTail=Buffer.alloc(ext.length);
assert.equal(fs.readSync(fd,actualTail,0,ext.length,prefix),ext.length);
fs.closeSync(fd);
assert(ext.equals(actualTail),'Unmatched proof tail');
assert.equal(origin.digest('hex'),'cc285f15a6f4141e1078a8e87a9182932f175a30af24362ebade5f63fd496f3c','Unexpected upstream proof');
assert.equal(sum.digest('hex'),'a080dc45ab08f53b735cb2915b0932e2fcc9a856be3727ce8d37080307360aff','Unexpected combined proof');
console.log('Verified SHA-256 hashes of the upstream proof, the proof tail and the combined export.');
const config=JSON.parse(fs.readFileSync(path.join(__dirname,'check.json'),'utf8'));
const expected={
  "export_file_path": "joint.ndjson",
  "permitted_axioms": [
    "propext",
    "Classical.choice",
    "Quot.sound"
  ],
  "unpermitted_axiom_hard_error": true,
  "nat_extension": true,
  "string_extension": true,
  "print_success_message": true,
  "pp_declars": [
    "GapProof.stewartClosed",
    "GapProof.compositeNeighbors",
    "OMA.S_oeis_a117896.a",
    "OMA.S_oeis_a117896.IsPerfectPower",
    "OMA.S_oeis_a088072.InSeq",
    "GapProof.ABCInput",
    "GapProof.rad"
  ],
  "pp_to_stdout": true,
  "num_threads": 6
};
assert.deepEqual(config, expected, 'Unexpected proof checker settings');
const res=spawnSync(bin,['check.json'],{cwd:__dirname,encoding:'utf8',maxBuffer:2**25});
if(res.error)throw res.error;
process.stdout.write(res.stdout);process.stderr.write(res.stderr);
assert.equal(res.status,0,'Nanoda did not exit successfully');
const msg=(res.stdout+'\n'+res.stderr).replaceAll('\r\n','\n');
assert(msg.includes('Checked 101757 declarations with no errors'),'Expected Nanoda v0.4.17 completion message');
for(const n of expected.pp_declars) {
  const kind = ['GapProof.stewartClosed','GapProof.compositeNeighbors'].includes(n) ? 'theorem' : 'def';
  assert(msg.split('\n').some(s => s.startsWith(kind+' '+n+' ')), 'Missing '+n);
}
assert.deepEqual(msg.split('\n').filter(s=>s.startsWith('axiom ')).map(s=>s.split(' ')[1].split('.{')[0]).sort(),
  [...expected.permitted_axioms].sort());
console.log('PASS. A117896 and A088072(ii) were checked.');

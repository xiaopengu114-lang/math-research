// Run with Node.js >= 24. No network calls.
// node verify.cjs path/to/nanoda_bin.exe
'use strict';
const fs=require('node:fs'),crypto=require('node:crypto'),path=require('node:path');
const {spawnSync}=require('node:child_process'),assert=require('node:assert/strict');
const {createHash}=crypto;
const sha = bytes => createHash('sha256').update(bytes).digest('hex');
const file=path.join(__dirname,'joint.ndjson');
const prefix=1532512175;
const bin=process.argv[2] ? path.resolve(process.argv[2]) : 'nanoda_bin';
const sum=createHash('sha256'),origin=createHash('sha256');
const fd=fs.openSync(file,'r'),buf=Buffer.alloc(1<<22);
const ext=fs.readFileSync(path.join(__dirname,'proof-tail.ndjson'));
assert.equal(sha(ext),'30c4750cc9b0324de21e9a3bdaa207baa5d1110785bda68428cae2ba03fe5c97','Unexpected proof tail');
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
assert.equal(origin.digest('hex'),'d8e2fd36bc8c5c7c614774a4962ec98801169bc0f10c1a8c0ba985288e228c98','Unexpected upstream proof');
assert.equal(sum.digest('hex'),'d13713307d77cdc5b13a891a02e5428785f1dcdb368b3149e55144c72966d7f9','Unexpected combined proof');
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
    "OAI.NumberTheory.Transcendence.qbar",
    "OAI.NumberTheory.Transcendence.logField",
    "OAI.NumberTheory.Transcendence.Exponential.ExpOverLog",
    "OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled",
    "MO401719.logField_spec",
    "MO401719.expOverLog_spec",
    "harmonic",
    "ArithmeticFunction.sigma",
    "OMA.S_mo_401719.L",
    "MO401719.injective",
    "MO401719.independent",
    "MO401719.independent_qbar",
    "MO401719.quotient_transcendental",
    "MO401719.step_R2_H2",
    "MO401719.rational_exp"
  ],
  "pp_to_stdout": true,
  "num_threads": 10
};
assert.deepEqual(config, expected, 'Unexpected proof checker settings');
const res=spawnSync(bin,['check.json'],{cwd:__dirname,encoding:'utf8',maxBuffer:2**25});
if(res.error)throw res.error;
process.stdout.write(res.stdout);process.stderr.write(res.stderr);
assert.equal(res.status,0,'Nanoda did not exit successfully');
const msg=(res.stdout+'\n'+res.stderr).replaceAll('\r\n','\n');
assert(msg.includes('Checked 142486 declarations with no errors'),'Expected Nanoda v0.4.17 completion message');
for(const n of expected.pp_declars) {
  const kind = n.startsWith('MO401719.') || n.endsWith('.assembled') ? 'theorem' : 'def';
  assert(msg.split('\n').some(s => s.startsWith(kind+' '+n+' ')), 'Missing '+n);
}
assert.deepEqual(msg.split('\n').filter(s=>s.startsWith('axiom ')).map(s=>s.split(' ')[1].split('.{')[0]).sort(),
  [...expected.permitted_axioms].sort());
console.log('PASS. All six MO401719 conclusions and both interface equalities were checked.');

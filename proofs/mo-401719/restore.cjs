// node restore.cjs path/to/ExponentialPowers.solution.ndjson.zst
// Source: https://math.mit.edu/~drew/schanuel/exports/ExponentialPowers.solution.ndjson.zst
// Requires Node.js >= 24. Writes a new joint.ndjson beside this script.
'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib');
const {pipeline}=require('node:stream/promises'),{createHash}=require('node:crypto');
const assert=require('node:assert/strict');
const src=process.argv[2]||'ExponentialPowers.solution.ndjson.zst';
const file=path.join(__dirname,'joint.ndjson');
async function main(){
 const ext=fs.readFileSync(path.join(__dirname,'proof-tail.ndjson'));
 assert.equal(createHash('sha256').update(ext).digest('hex'),'30c4750cc9b0324de21e9a3bdaa207baa5d1110785bda68428cae2ba03fe5c97','Unexpected proof tail');
 const base=createHash('sha256'), whole=createHash('sha256');
 let length=0;
 const d=zlib.createZstdDecompress({chunkSize:1<<20});
 d.on('data', b=>{base.update(b); whole.update(b); length+=b.length});
 await pipeline(fs.createReadStream(src),d,fs.createWriteStream(file,{flags:'wx'}));
 assert.equal(length,1532512175);
 assert.equal(base.digest('hex'),'d8e2fd36bc8c5c7c614774a4962ec98801169bc0f10c1a8c0ba985288e228c98','Unexpected MIT export');
 assert.equal(whole.update(ext).digest('hex'),'d13713307d77cdc5b13a891a02e5428785f1dcdb368b3149e55144c72966d7f9');
 fs.appendFileSync(file,ext);
 console.log('Checked the MIT export and reconstructed joint.ndjson. Next run verify.cjs.');
}
main().catch(e=>{console.error(e);process.exitCode=1});

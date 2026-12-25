// node restore.cjs path/to/ClassicalABC.solution.ndjson.zst
// Source: https://math.mit.edu/~drew/abc/exports/ClassicalABC.solution.ndjson.zst
// Requires Node.js >= 24. Writes a new joint.ndjson beside this script.
'use strict';
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib');
const {pipeline}=require('node:stream/promises'),{createHash}=require('node:crypto');
const assert=require('node:assert/strict');
const src=process.argv[2]||'ClassicalABC.solution.ndjson.zst';
const file=path.join(__dirname,'joint.ndjson');
async function main(){
 const ext=fs.readFileSync(path.join(__dirname,'proof-tail.ndjson'));
 assert.equal(createHash('sha256').update(ext).digest('hex'),'0a9796e29b9fc74307a64933b1d8a56fbdb2147c0042a9b5c339d47e6d7d1cf9','Unexpected proof tail');
 const base=createHash('sha256'), whole=createHash('sha256');
 let length=0;
 const d=zlib.createZstdDecompress({chunkSize:1<<20});
 d.on('data', b=>{base.update(b); whole.update(b); length+=b.length});
 await pipeline(fs.createReadStream(src),d,fs.createWriteStream(file,{flags:'wx'}));
 assert.equal(length,920430309);
 assert.equal(base.digest('hex'),'cc285f15a6f4141e1078a8e87a9182932f175a30af24362ebade5f63fd496f3c','Unexpected MIT export');
 assert.equal(whole.update(ext).digest('hex'),'d52f3b2fbd54e9925fd7e6a2ee3f1187356c9ef2e81af438248d615dfb90af45');
 fs.appendFileSync(file,ext);
 console.log('Checked the MIT export and reconstructed joint.ndjson. Next run verify.cjs.');
}
main().catch(e=>{console.error(e);process.exitCode=1});

// Recover the original MIT export from the full package without downloading it again.
'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),crypto=require('node:crypto');
const {pipeline}=require('node:stream/promises');
const joint='joint.ndjson',base='ExponentialPowers.solution.ndjson';
const length=1532512175,ext=fs.readFileSync('proof-tail.ndjson');
assert.equal(fs.statSync(joint).size,length+ext.length);
assert.equal(crypto.createHash('sha256').update(ext).digest('hex'),'30c4750cc9b0324de21e9a3bdaa207baa5d1110785bda68428cae2ba03fe5c97');
const fd=fs.openSync(joint,'r'),tail=Buffer.alloc(ext.length);
assert.equal(fs.readSync(fd,tail,0,ext.length,length),ext.length);fs.closeSync(fd);
assert(tail.equals(ext));
async function main(){
 const hash=crypto.createHash('sha256'),src=fs.createReadStream(joint,{end:length-1});
 src.on('data',b=>hash.update(b));
 await pipeline(src,fs.createWriteStream(base,{flags:'wx'}));
 assert.equal(hash.digest('hex'),'d8e2fd36bc8c5c7c614774a4962ec98801169bc0f10c1a8c0ba985288e228c98');
 console.log('Extracted and checked the original MIT proof file.');
}
main().catch(e=>{console.error(e);process.exitCode=1});

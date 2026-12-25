// Recover the original MIT export from the full package without downloading it again.
'use strict';
const fs=require('node:fs'),assert=require('node:assert/strict'),crypto=require('node:crypto');
const {pipeline}=require('node:stream/promises');
const joint='joint.ndjson',base='FourExponentials.solution.ndjson';
const length=1426326755,ext=fs.readFileSync('proof-tail.ndjson');
assert.equal(fs.statSync(joint).size,length+ext.length);
const fd=fs.openSync(joint,'r'),tail=Buffer.alloc(ext.length);
assert.equal(fs.readSync(fd,tail,0,ext.length,length),ext.length);fs.closeSync(fd);
assert(tail.equals(ext));
async function main(){
 const hash=crypto.createHash('sha256'),src=fs.createReadStream(joint,{end:length-1});
 src.on('data',b=>hash.update(b));
 await pipeline(src,fs.createWriteStream(base,{flags:'wx'}));
 assert.equal(hash.digest('hex'),'c6f576896a96c802a19c76ddf4357753ec233faff2b315e798f239bd3f0dcc53');
 console.log('Extracted and checked the original MIT proof file.');
}
main().catch(e=>{console.error(e);process.exitCode=1});

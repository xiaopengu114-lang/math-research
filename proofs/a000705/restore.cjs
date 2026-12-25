// Supply the unmodified FourExponentials.solution.ndjson.zst from
// https://math.mit.edu/~drew/schanuel/exports/FourExponentials.solution.ndjson.zst
// Node >= 24. Rebuild the full export from the MIT file and our proof tail.
const fs=require('node:fs'),path=require('node:path'),zlib=require('node:zlib');
const {pipeline}=require('node:stream/promises'),crypto=require('node:crypto'),assert=require('node:assert/strict');
const src=process.argv[2]||'FourExponentials.solution.ndjson.zst';
const file=path.resolve(__dirname,'joint.ndjson');
const tail=path.resolve(__dirname,'proof-tail.ndjson');
async function main(){
 const h=crypto.createHash('sha256');
 const d=zlib.createZstdDecompress({chunkSize:512*1024});
 d.on('data',b=>h.update(b));
 await pipeline(fs.createReadStream(src),d,fs.createWriteStream(file,{flags:'wx'}));
 assert.equal(h.digest('hex'),'c6f576896a96c802a19c76ddf4357753ec233faff2b315e798f239bd3f0dcc53');
 const ext=fs.readFileSync(tail);
 assert.equal(crypto.createHash('sha256').update(ext).digest('hex'),'398041baed3cdd12face0d2c005cfb2ac286ac1bc0c78558ebe0d5c01f10b77d');
 fs.appendFileSync(file,ext);
 console.log('Reconstructed joint.ndjson, ready to run verify.cjs');
}
main().catch(e=>{console.error(e);process.exitCode=1});

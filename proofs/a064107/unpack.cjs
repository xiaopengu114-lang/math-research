'use strict';
const zlib = require('node:zlib'), fs = require('node:fs'), assert = require('node:assert/strict');
const {pipeline} = require('node:stream/promises');
const {createHash} = require('node:crypto');
const path = require('node:path');
const cert = 'd8e2fd36bc8c5c7c614774a4962ec98801169bc0f10c1a8c0ba985288e228c98';
const dest = path.join(__dirname,'ExponentialPowers.solution.ndjson');
async function main() {
 const z = zlib.createZstdDecompress({chunkSize: 1<<20});
 const hash = createHash('sha256');
 z.on('data',b=>hash.update(b));
 await pipeline(fs.createReadStream(process.argv[2]||dest+'.zst'),z,fs.createWriteStream(dest,{flags:'wx'}));
 assert.equal(hash.digest('hex'),cert);
 console.log('Uncompressed MIT solution verified',cert,fs.statSync(dest).size);
}
main().catch(e=>{console.error(e);process.exitCode=1});

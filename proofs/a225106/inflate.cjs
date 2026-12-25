const fs=require('node:fs'),z=require('node:zlib'),crypto=require('node:crypto');
const hash=crypto.createHash('sha256'),fn='ClassicalABC.solution.ndjson';
const d=z.createZstdDecompress();d.on("data",ch=>hash.update(ch));
require("node:stream").pipeline(fs.createReadStream(fn+'.zst'),d,fs.createWriteStream(fn),e=>{if(e)throw e;let v=hash.digest("hex");console.log(v);require("node:assert/strict").equal(v,'cc285f15a6f4141e1078a8e87a9182932f175a30af24362ebade5f63fd496f3c')})

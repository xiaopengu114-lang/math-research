const {spawnSync} = require('node:child_process'),fs = require('node:fs');
function run(file, args, stdout='inherit') {
 const r=spawnSync(file,args,{stdio:['ignore',stdout,'inherit']});
 if(r.error)throw r.error;
 if(r.status!==0)throw Error(file+' failed '+r.status)
}
if(process.argv[2] !== '--export-only'){
 for(const name of ['Gaps'])
   run('lean',['-j','4','-R','.','-o',name+'.olean',name+'.lean']);
}
const fd=fs.openSync('local.ndjson','w');
try{run(process.argv[3]||'lean4export','Gaps -- Quot Quot.mk Quot.lift Quot.ind GapProof.stewart GapProof.sandwiches propext Quot.sound Classical.choice Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam'.split(' '),fd)}
finally{fs.closeSync(fd)}

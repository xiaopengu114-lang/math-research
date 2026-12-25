// Compare the exact statement text with the pinned Left to Solve files.
// Optional arguments point to a local checkout of the two original files.
'use strict';
const fs = require('node:fs'), path = require('node:path'), assert = require('node:assert/strict');
const read = file => fs.readFileSync(path.join(__dirname, file),'utf8').replaceAll('\r\n','\n');
const {statement:s, reduction:r, commit} = JSON.parse(read('targets.json'));
const proof = read('MO401719.lean'), audit = read('Audit.lean'), wrapper = read('WithOAI.lean');
function compact(t){return t.replace(/\s+/g,' ').trim()}
function expect(t, target) {assert(compact(t).includes(compact(target)),target)}
expect(proof, 'namespace OMA.S_mo_401719');
expect(proof, s.definition);
for (const [name,src,g] of [['injective','injective_of_expOverLog',s.goal],['step_R2_H2','step_of_expOverLog',r.goal]]) {
  expect(proof,'theorem '+src+' (h : ExpOverLog) : '+g+' := by');
  expect(audit,'theorem check_'+name+' (h : ExpOverLog) : '+g+' := @MO401719.'+src+' h');
  expect(wrapper,'theorem '+name+' : '+g+' := @MO401719.'+src+' ExpOverLog.assembled');
}
console.log('Matched L, main and R2.H2 to the pinned target excerpts at '+commit+'.');
if(process.argv.length>2) {
  assert.equal(process.argv.length,4,'supply both the statement and the reduction');
  for(const [target,i] of [[s,2],[r,3]]) {
    const b=fs.readFileSync(process.argv[i],'utf8').replaceAll('\r\n','\n');
    const h=require('node:crypto').createHash('sha1').update('blob '+Buffer.byteLength(b)+'\0').update(b).digest('hex');
    assert.equal(h,target.blob,target.path);
    if(i===2) {
      expect(b,s.definition);
      expect(b,'theorem main : '+s.goal+' := by');
    } else expect(b,'def H2 : Prop := '+r.goal);
    console.log('Checked pinned source and declaration in '+target.path+'.');
  }
}

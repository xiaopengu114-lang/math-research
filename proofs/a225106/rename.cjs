// Keep the older order lemmas separate when the Lean 4.34.1 export
// uses a different binder order. Only name nodes are changed. All references
// still point to the exact same indices and all proof terms are unchanged.
'use strict';
const fs=require('node:fs'), assert=require('node:assert/strict');
const aliases=new Set(["add_le_add_right","add_lt_add_right","lt_add_of_pos_right","le_of_add_le_add_left","add_lt_add_left","le_of_add_le_add_right","add_le_add_left","add_le_add","add_lt_add_of_lt_of_lt","add_lt_add","add_lt_add_iff_left","add_lt_add_of_le_of_lt","add_lt_add_iff_right","add_le_add_iff_right","lt_add_of_lt_of_pos","Left.add_pos","add_pos","le_add_of_le_of_nonneg","le_add_of_nonneg_of_le","add_eq_zero_iff_of_nonneg","add_lt_of_lt_of_nonpos","Left.add_neg_of_neg_of_nonpos","add_neg_of_neg_of_nonpos","le_add_iff_nonneg_right","add_right_mono","add_left_mono","add_lt_of_neg_left","le_add_of_nonneg_right","mul_le_mul_left","le_mul_of_one_le_of_le","mul_le_mul_right","mul_le_mul'","add_right_strictMono","Left.add_nonneg","add_nonneg","le_add_of_nonneg_left","lt_add_iff_pos_right","lt_add_iff_pos_right._simp_1","lt_add_iff_pos_left","add_lt_iff_neg_left","le_add_iff_nonneg_left","le_add_iff_nonneg_left._simp_1","add_le_iff_nonpos_right","lt_add_of_lt_of_nonneg","Left.add_pos_of_pos_of_nonneg","add_pos_of_pos_of_nonneg","lt_add_of_nonneg_of_lt","Right.add_pos_of_nonneg_of_pos"]);
for(const n of ["add_lt_of_neg_of_le","add_lt_of_le_of_neg","add_le_of_nonpos_left","lt_add_of_pos_left","add_lt_of_lt_of_neg","Left.add_neg","add_neg","mul_right_mono","le_of_add_le_of_nonneg_left","add_lt_add_of_lt_of_le","add_le_of_le_of_nonpos","Left.add_nonpos","add_nonpos","add_lt_of_lt_of_neg'","Left.add_neg'","add_neg'","lt_add_of_lt_of_pos'","add_pos'","Left.add_pos'"])aliases.add(n);const names=[''],renamed=new Set();
const src=fs.readFileSync('local.ndjson','utf8').split('\n');
const used=new Set();
for(let i=0;i<src.length;i++){
 const l=src[i];if(!l.includes('"in":')&&!l.includes('"thm":'))continue;
 let x=JSON.parse(l);
 if(x.thm){used.add(x.thm.name);continue}
 if(!x.in)continue;
 const u=x.str||x.num;
 const n=names[x.in]=(names[u.pre]?names[u.pre]+'.':'')+(u.str??u.i);
 if(!aliases.has(n))continue;
 assert(x.str);renamed.add(x.in);x.str.str+='__A225106_433';src[i]=JSON.stringify(x);
}
for(const id of renamed)assert(used.has(id),'not a theorem: '+names[id]);
fs.writeFileSync('compat.ndjson',src.join('\n'));
console.log('Reserved unique names for',renamed.size,'local theorems.');

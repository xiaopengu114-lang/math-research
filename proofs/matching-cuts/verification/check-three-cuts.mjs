import assert from 'node:assert/strict';
// Split I4 x I4 by crossing the high bits. Low bits use the ordinary equality.
function D(i,j){return Number(i===j)}
function E(a,b){return b-a}
function split(a,b,c,d) {
  const low=D(a%2,c%2)*D(b%2,d%2);
  [a,b,c,d]=[a,b,c,d].map(v=>v>>1);
  return [low*D(a,b)*D(c,d),low*E(a,d)*E(c,b)];
}
// B=sum U(i,x1,y2) V(i,y1,x2), where i = 2*(x1 % 2) + (y2 % 2).
function U(i,a,d){return D(i,2*(a%2)+d%2)*E(a>>1,d>>1)}
function mat(){return Array.from({length:64},()=>Array(64).fill(0))}
const M=[mat(),mat(),mat()];
let count=0,cancel=0;
for(let p=0;p<4096;p++){
 let [a,b,e,c,d,f]=Array.from({length:6},(_,i)=>(p>>(2*i))&3);
 let [A,B]=split(a,b,c,d);
 assert.equal(A+B,D(a,c)*D(b,d));
 let L=0,R=0;
 for(let i=0;i<4;i++) for(let j=0;j<4;j++){
   let [l,r]=split(i,e,j,f);
   let uv=U(i,a,d)*U(j,c,b);
   L+=l*uv; R+=r*uv;
 }
 assert(L+R===B*D(e,f));
 const v=[R,L,A*D(e,f)];
 assert.equal(v.reduce((s,x)=>s+x,0),D(a,c)*D(b,d)*D(e,f));
 count++;if(v.some(x=>x<0))cancel++;
 for(let i=0;i<3;i++){
   let x=[a,b,e],y=[c,d,f];[x[i],y[i]]=[y[i],x[i]];
   const id=z=>z.reduce((w,k)=>w*4+k,0);
   M[i][id(x)][id(y)]=v[i];
 }
}
// Exact rational rank by fraction-free row elimination with gcd normalization.
function rank(m){
 let A=m.map(row=>row.map(BigInt)), k=0;
 function gcd(a,b){return b?gcd(b,a%b):a<0n?-a:a}
 for(let j=0;j<64;j++){
  const p=A.findIndex((row,i)=>i>=k&&row[j]!==0n);
  if(p<0)continue;
  [A[p],A[k]]=[A[k],A[p]];
  for(let h=k+1;h<64;h++)if(A[h][j]){
   let row=A[h].map((x,i)=>x*A[k][j]-A[k][i]*A[h][j]);
   let g=row.reduce(gcd,0n)||1n;
   A[h]=row.map(x=>x/g);
  }
  k++;
 }
 return k;
}
const ranks=M.map(rank);assert.deepEqual(ranks,[4,4,16]);
console.log({count,cancel,ranks});
for(let i=0;i<=2000;i++){
 let x=i/1000,y=Math.sqrt(4-x*x),s=Math.sqrt(1-x*x/4);
 let u=[[-x/2,s],[-x/2,-s],[1,0]];
 let r=u.map((_,j)=>Math.hypot(...[0,1].map(k=>u.reduce((a,z,h)=>a+z[k]*(h===j?-1:1),0))));
 const target=[Math.hypot(y,1),Math.hypot(y,1),1+x];
 assert(r.every((a,h)=>Math.abs(a-target[h])<1e-10));
}
console.log("2001 direction checks passed");

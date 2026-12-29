// Node.js 20+, no packages. All certificate inequalities use BigInt.
'use strict';
const assert = require('node:assert/strict');
function Q(a,b=1n) { return [BigInt(a),BigInt(b)]; }
function mul([a,b],[c,d]) { return Q(a*c,b*d); }
function add([a,b],[c,d]) { return Q(a*d+c*b,b*d); }
function lt([a,b],[c,d]) { assert.ok(b>0n && d>0n && a*d<c*b); }
function dec(n) { return Q(n,1000000); }
// Positive atanh series. The upper bound replaces all remaining
// denominators by 2N+1, then sums the geometric progression.
function logBounds(a,b=1,N=45) {
  const s=BigInt(a-b), t=BigInt(a+b);
  assert.ok(s>0n && t>s);
  let lo=Q(0), z=Q(2n*s,t), zz=Q(s*s,t*t);
  for(let j=0;j<N;j++){
    lo=add(lo,mul(z,Q(1,2*j+1))); z=mul(z,zz);
  }
  return [lo,add(lo,mul(z,Q(t*t,BigInt(2*N+1)*(t*t-s*s))))];
}
const [l2,u2]=logBounds(2);
lt(dec(690000),l2); lt(u2,dec(694000));
lt(logBounds(3)[1],dec(1100000));
lt(dec(1224100),logBounds(500,147)[0]);
lt(logBounds(4,3)[1],dec(4*71921));
lt(logBounds(10,1,85)[1],Q(230258512,100000000));
lt(logBounds(1589,1000)[1],dec(464000));
lt(Q(1,8192n**2n),Q(1,400n**3n));
lt(add(Q(4),mul(Q(3,400),Q(1589,1000))),Q(1589n**3n,1000n**3n));
lt(Q(1,8191),dec(200));
const gain=add(mul(Q(21,20),add(dec(1224100-71921),Q(-115129256,100000000))),Q(85,100));
lt(mul(Q(13,10),dec(5*130900)),gain);
lt(dec(130900),dec(146745)); lt(dec(42020),Q(107545,2000000));
lt(add(Q(7,78),dec(5*130900-4*121990-146745)),dec(110000));
lt(add(dec(42020),Q(-1,26)),dec(4000));
const rhs=add(add(dec(232000-256040),mul(dec(360000),dec(1100000))),
              add(mul(dec(4000),dec(694000)),mul(dec(42020),dec(200))));
const delta=add(dec(130900+42020),Q(-1,6));
lt(Q(0),delta); lt(rhs,mul(Q(60),delta)); lt(Q(60),mul(Q(87),dec(690000)));
console.log('D comparison: rational inequalities OK; H < 60; M < 2^87.');
const cap=1n<<87n;
const powers=new Set();
for(let q=5n;q<87n;q++){
  for(let y=2n;;y++){
    const v=y**q;
    if(v>=cap/2n) break;
    powers.add(v);
  }
}
function exactPower(t,k){
  let lo=1n,hi=1n<<((86n+k-1n)/k);
  while(hi-lo>1n){
    const mid=(lo+hi)>>1n;
    if(mid**k<=t) lo=mid; else hi=mid;
  }
  return lo**k===t;
}
let pairs=0;
for(let p=5n;p<87n;p++){
  for(let m=3n;;m+=2n){
    const x=m**p;
    if(x>=cap) break;
    const t=(x-1n)/2n;
    assert.ok(!powers.has(t)&&!exactPower(t,3n)&&!exactPower(t,4n),
              'counterexample at m='+m+', p='+p);
    ++pairs;
  }
}
console.log('S:',pairs,'odd base/exponent pairs; 0 hits.');
let X=1n,Y=0n;
const a=[0n];
for(let j=1;j<=100;j++){
  [X,Y]=[3n*X+4n*Y,2n*X+3n*Y];
  assert.equal(X*X-2n*Y*Y,1n);
  a.push(X*X);
  if(j===1) a.push(243n);
}
const D=[-1n,35n,-35n,1n],P=[0n,-9n,72n,7901n,-8182n,234n];
for(let n=0;n<a.length;n++){
  const coeff=D.reduce((s,c,j)=>s+c*(a[n-j]??0n),0n);
  assert.equal(coeff,P[n]??0n);
}
console.log('GF: 101 positive coefficients checked; first six:',a.slice(1,7).join(', '));

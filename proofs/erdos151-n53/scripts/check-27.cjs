// Usage: node check-27.cjs r38_27.g6.gz
// Catalogue: https://users.cecs.anu.edu.au/~bdm/data/r38_27.g6.gz
const fs = require("node:fs");
const zlib = require("node:zlib");
const crypto = require("node:crypto");
const assert = require("node:assert/strict");

const compressed = fs.readFileSync(process.argv[2]);
const sha256 = crypto.createHash("sha256").update(compressed).digest("hex");
assert.equal(sha256, "9a2e9723342872c95327c5bc194f5d22764b87f079047bcffcba359abf5cc7b5");
const records = zlib.gunzipSync(compressed).toString("ascii").trimEnd().split(/\r?\n/);
const orders = new Uint8Array(27);
let minDegree = 27;
let minEdges = 352;
const profiles = new Map();
for (const line of records) {
  assert.equal(line.charCodeAt(0) - 63, 27);
  assert.equal(line.length, 60);
  orders.fill(0);
  let p = 0;
  for (let j = 1; j < 27; j++) {
    for (let i = 0; i < j; i++, p++) {
      if ((((line.charCodeAt(1 + Math.floor(p / 6)) - 63) >> (5 - p % 6)) & 1) === 1) {
        orders[i]++;
        orders[j]++;
      }
    }
  }
  const counts = Array(8).fill(0);
  for (const degree of orders) {
    assert(degree <= 7);
    counts[degree]++;
    minDegree = Math.min(minDegree, degree);
  }
  minEdges = Math.min(minEdges, orders.reduce((a, b) => a + b) / 2);
  profiles.set(counts.join(","), counts);
}
assert.equal(records.length, 477142);
assert.equal(minEdges, 85);

// For each graph profile take the k smallest degrees. The sum over any
// specified set of k vertices is at least the minimum of these prefix sums.
const lower = Array(28).fill(Infinity);
for (const counts of profiles.values()) {
  let k = 0;
  let sum = 0;
  lower[0] = 0;
  for (let d = 0; d <= 7; d++) {
    for (let i = 0; i < counts[d]; i++) {
      sum += d;
      lower[++k] = Math.min(lower[k], sum);
    }
  }
}
assert.deepEqual(lower.slice(1, 6), [4, 9, 14, 20, 26]);
// Five core vertices would have combined degree at most 5*(7+3).
assert(2 * lower[5] > 5 * 10);
// For smaller intersections each has residual degree at most (m-1)+3.
for (let m = 1; m <= 4; m++) assert(2 * lower[m] > m * (m + 5));
console.log(JSON.stringify({
  sha256,
  graphCount: records.length, profileCount: profiles.size, minDegree, minEdges,
  minDegreeSumOnKVertices: lower
}, null, 2));

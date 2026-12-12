# MO 314229: area sieve for a fixed 140-square and the N = 48 complements

2026-12-12 · Research note, not a solution or a Lean submission. Research assisted by Codex (GPT-6.3 Astra); the checks below distinguish independent checks from the original computation.

[Original question](https://mathoverflow.net/questions/314229/tiling-squares-with-oblongs) · [Left to Solve](https://lefttosolve.com/p/mo-314229) · [Exact R2 reduction](https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-314229.R2.lean)

**Scope.** R2.H2 retains one of seven specified inventories, each tiling a 140×140 square, and asks for the remaining tiles among 1 through N to tile **one** other square, for some N ≥ 48. The original question also permits other inventories and partitions into more than two squares. The seven anchor inventories are attributed upstream to @yuka30240 (desk note 1114138); the [merged R2.H1 proof](https://github.com/lefttosolve2/open-math-agents/pull/238920) is credited to @7MianK.

### Independently checked area results

If the other square has side s, its area is
`F(N) = N(N+1)(N+2)/3 − 19600 = s²`.
A separate exact integer enumeration for every 48 ≤ N ≤ 2,000,000 found only these area-compatible pairs:

| N | s |
|---:|---:|
| 48 | 140 |
| 624 | 9,020 |
| 29,400 | 2,910,600 |

For example, at N = 29,400 the expansion
`F(N) = N²(N/3+1) + 2N/3 − 19600` becomes `(99N)²`.
I also checked each of the seven anchor coordinate records cell by cell and checked its complementary inventory. This confirms the first squares, not the impossibility of the second squares.

### An infinite family excluded by area

For positive integers p,q with `p ≥ 256q³` and `p ≥ q⁴`, suppose
`|q²(N+1) − 3p²| ≤ 2√p`. Then F(N) is not an integer square.

**Proof.** Put c = q²(N+1) − 3p² and B = 3p³ + 3pc/2. If s² = F(N), take s ≥ 0 and expand:
```text
D = (q³s)² − B²
  = (3c² − 4q⁴)p²/4 + (c³ − cq⁴)/3 − 19600q⁶.
```
The middle term has absolute value at most 8p^(3/2)/3 ≤ p²/6: c³ and cq⁴ have the same sign, |c| ≤ 2√p, and q⁴ ≤ p. The last term has magnitude < 3p²/10. The integer 3c² − 4q⁴ cannot be zero (√3 is irrational) or 1 (reduce modulo 3). If it is positive then D ≥ (1/2−1/6−3/10)p² > 0; if negative then D ≤ (−1/4+1/6)p² < 0. Also p ≥ q⁴ and c² ≤ 4p give
`−p³ − p²/2 < D ≤ 3p³ − 5p²/6`.
Since B ≥ 3p³ − 3p^(3/2), p ≥ 256 implies |D| < B−1/4. But B is a positive integer or half-integer. For any nonnegative integer different from B the squared distance from B² is at least B−1/4. Equality with B is excluded by D ≠ 0. Contradiction.

In particular, among N ≥ 48 with `|N+1−3t²| ≤ 2√t` for some positive integer t, the only area-compatible N are 48 and 29,400. Use q = 1 and p = t for t ≥ 256. For 1 ≤ t < 256 an exact check of the 10,873 finite pairs completes the result; this family does not include N = 624.

```python
from math import isqrt

def area(n):
    return n*(n+1)*(n+2)//3 - 19600

def hits(ns):
    for n in ns:
        a = area(n)
        s = isqrt(a)
        if s*s == a:
            yield n, s

assert list(hits(range(48, 2_000_001))) == [
    (48, 140), (624, 9020), (29400, 2910600)
]
band = [3*t*t+c-1 for t in range(1,256)
        for c in range(-isqrt(4*t), isqrt(4*t)+1) if 3*t*t+c-1 >= 48]
assert len(band) == 10873
assert list(hits(band)) == [(48, 140), (29400, 2910600)]
```

### What the larger Codex computation reports

The round-eight computation reports that at **N = 48** all seven official complements have no tiling, with no budget-capped cases left. It also reports the same obstruction for 19 additional 140-square inventories constructed in that round. The search first enumerates potential outer edges, uses necessary one-dimensional projection tests, and then checks geometrically consistent frames and their interiors. The separate modular area sieve reports no other area hits up to 10¹⁶. I did not independently replay either full search here, so those claims are computational reports, not independent or Lean verification. The source archive SHA-256 is `5cb623fa05295c9c70d51d916ca11490a022931838fd0b9c52cbc982042ebf71`.

**Implication if the N = 48 exhaustive result is replayed:** R2.H2 would have no possible N below 624. N = 624 merely survives the area test; it is not a construction. The original problem remains open, and no priority or points are claimed.

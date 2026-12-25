"""Exact finite check. Run with Python 3.8+ (standard library only)."""
from math import isqrt

L = 1 << 75
# y >= 2 and y**q < L implies q < 75.  All q >= 5 are cheap to tabulate.
large = {}
for q in range(5, 75):
    y = 2
    while y**q < L:
        large.setdefault(y**q, (y, q))
        y += 1


def witness(n):
    if n in large:
        return large[n]
    y = isqrt(isqrt(n))
    if y**4 == n:
        return (y, 4)
    lo, hi = 1, 1 << 25   # lo**3 <= n < hi**3
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if mid**3 <= n:
            lo = mid
        else:
            hi = mid
    if lo**3 == n:
        return (lo, 3)
    return None


bases = tests = 0
hits = []
for p in range(5, 75):
    m = 3
    while (x := m**p) < L:
        bases += 1
        for z in [(x - 1) // 2] + [x + d for d in (-8, -4, -2, 2, 4, 8)]:
            if 2 <= z < L:
                tests += 1
                w = witness(z)
                if w is not None:
                    hits.append((m, p, z, w))
        m += 2
print("base/exponent pairs:", bases, "tests:", tests, "hits:", hits)
if hits:
    raise SystemExit(1)

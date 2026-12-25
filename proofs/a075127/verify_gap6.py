"""Exact check for gap six, using modular filters and binary search."""
L = 1 << 110
# For q >= 8, y < 2**(110/8); the table is small.
high = set()
for q in range(8, 110):
    y = 2
    while (z := y**q) < L:
        high.add(z)
        y += 1
# Sixth powers are cubes. Rejection by a residue filter is exact.
filters = {3: (7,13,19,31,37,43,61), 4: (16,5,13,17,29,37),
           5: (11,31,41,61,71), 7: (29,43,71,113)}
tables = {q: [(r, {pow(i,q,r) for i in range(r)}) for r in mods]
          for q, mods in filters.items()}


def perfect(z):
    if z in high:
        return True
    for q, checks in tables.items():
        for r, residues in checks:
            if z % r not in residues:
                break
        else:
            lo, hi = 1, 1 << ((110+q-1)//q)
            while hi - lo > 1:
                mid = (lo + hi) // 2
                if mid**q <= z:
                    lo = mid
                else:
                    hi = mid
            if lo**q == z:
                return True
    return False


bases = tests = 0
hits = []
for p in range(5, 110):
    m = 3
    while (x := m**p) < L:
        bases += 1
        for z in (x - 6, x + 6):
            if 2 <= z < L:
                tests += 1
                if perfect(z):
                    hits.append((m,p,z))
        m += 2
print("base/exponent pairs:", bases, "tests:", tests, "hits:", hits)
if hits:
    raise SystemExit(1)

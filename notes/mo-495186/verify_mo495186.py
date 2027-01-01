"""Reproducible exact-arithmetic certificates for MO495186 (Python 3)."""
from fractions import Fraction as F
from math import lcm


D = F(400, 9)
A = 2 * D + 4
P = (-F(500, 9), F(2000, 27))  # shifted coordinate z=x-D
U = (F(0), F(0))
T = (-D, 2 * D)
GRID = 10**100


class Interval:
    """Closed rational interval rounded OUT to a fixed decimal grid."""

    def __init__(self, lo, hi=None):
        lo, hi = F(lo), F(lo if hi is None else hi)
        assert lo <= hi
        self.lo = F((lo * GRID).__floor__(), GRID)
        self.hi = F((hi * GRID).__ceil__(), GRID)

    @staticmethod
    def coerce(other):
        return other if isinstance(other, Interval) else Interval(other)

    def __add__(self, other):
        other = self.coerce(other)
        return Interval(self.lo + other.lo, self.hi + other.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-self.coerce(other))

    def __rsub__(self, other):
        return self.coerce(other) + (-self)

    def __mul__(self, other):
        other = self.coerce(other)
        corners = [x * y for x in (self.lo, self.hi) for y in (other.lo, other.hi)]
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def __truediv__(self, other):
        other = self.coerce(other)
        assert other.hi < 0 or other.lo > 0, (other.lo, other.hi)
        return self * Interval(1 / other.hi, 1 / other.lo)

    def __rtruediv__(self, other):
        return self.coerce(other) / self

    def square(self):
        corners = [self.lo**2, self.hi**2]
        return Interval(0 if self.lo <= 0 <= self.hi else min(corners), max(corners))

    def abs(self):
        if self.lo >= 0:
            return self
        if self.hi <= 0:
            return -self
        return Interval(0, max(-self.lo, self.hi))

    def floor(self):
        assert self.lo.__floor__() == self.hi.__floor__()
        return self.lo.__floor__()

    def show(self, digits=24):
        scale = 10**digits
        def format_floor(n):
            return f"{n // scale}.{n % scale:0{digits}d}"
        if self.lo < 0:
            return f"[{self.lo}, {self.hi}]"
        return f"[{format_floor((self.lo * scale).__floor__())}, {format_floor((self.hi * scale).__ceil__())}]"


def g(q):
    return (800*q - 400 - 9*(1-q)**2)/(400 + 9*(1-q)**2)


def folded_inverse(q, depth=100):
    """Track signs using monotonic g, then compose exact inverse tent branches."""
    q = Interval(q)
    signs = []
    for _ in range(depth):
        gl, gh = g(q.lo), g(q.hi)
        assert gl > 0 or gh < 0
        signs.append(gl > 0)
        q = Interval(min(gl**2, gh**2), max(gl**2, gh**2))
    lo, hi = F(0), F(1, 2)
    for left in reversed(signs):
        lo, hi = (lo/2, hi/2) if left else ((1-hi)/2, (1-lo)/2)
    return Interval(lo, hi)


def ec_double(point):
    z, y = point
    m = (3*z*z + 2*A*z + D*D) / (2*y)
    newz = m*m - A - 2*z
    return newz, m*(z-newz)-y


def ec_add(point, other):
    z, y = point
    zz, yy = other
    m = (yy-y)/(zz-z)
    newz = m*m - A-z-zz
    return newz, m*(z-newz)-y


def normalized(point):
    z, y = point
    return (z-D)/(z+D), y/(2*z)


def verify():
    alpha, length = folded_inverse(F(4, 9)), folded_inverse(F(100, 109))
    assert (alpha * 2**32).floor() == 1153627767
    assert (length * 2**32).floor() == 400559872
    assert F(1153627767,2**32) < alpha.lo <= alpha.hi < F(1153627768,2**32)
    assert F(400559872,2**32) < length.lo <= length.hi < F(400559873,2**32)
    assert F('0.2685998955657897433') < alpha.lo <= alpha.hi < F('0.2685998955657897437')
    assert F('0.0932626130361591879') < length.lo <= length.hi < F('0.0932626130361591881')
    print('alpha', alpha.show(30), 'L', length.show(30))

    d, e = 4*alpha-1, 3-11*alpha
    w = length-d
    u, v = 2*d-3*e, 2*e-d
    def positive(*values):
        assert all(value.lo > 0 for value in values)
    positive(w, e-w, d-e, length-d, d+e-length,
             w-u, v-(w-u), w-v, d-e-w, d-e+e-w,
             e-(u+v), u-v+(w-u), w-(w+u-v))
    # Check all irrelevant time differences using a nearest integer.
    for j in range(1, 15):
        r = j * alpha
        k = (r + F(1, 2)).floor()
        if j not in (4, 11):
            positive((r-k).abs()-length)
    print('return-table inequalities and all excluded steps 1..14 verified')
    print('d,e,w,u,v:', *(x.show(20) for x in (d,e,w,u,v)))

    hits = []
    for n in range(1, 10001):
        pos = n*alpha
        centered = (pos-pos.floor()-F(1, 2)).abs()
        if centered.hi < length.lo/2:
            hits.append(n)
        else:
            assert centered.lo > length.hi/2, n
    known = [2,13,28,39,54,65,69,80,95,106,110,121,132,136,147,162,173,177,188,203,214,229,240,244,255,270,281,296,307,311,322,337,348,363,374,378,389,404,415,419,430,445,456,471,482,486,497,512]
    assert [n for n in hits if n <= 512] == known
    patterns = {(11,15,11,15,11,4):'A',(11,15,11,4):'B',(11,11,4):'C'}
    blocks = []
    gaps = []
    start = hits[0]
    for left, right in zip(hits, hits[1:]):
        gap = right-left
        assert gap in (4,11,15)
        gaps.append(gap)
        if gap == 4:
            blocks.append((start, patterns[tuple(gaps)], right))
            start, gaps = right, []
    old = 'ABCBAAABAAABCBA' + 'ABCBABCBAAABAAA'
    actual = ''.join(b[1] for b in blocks)
    assert actual[:37] == 'ABCBAAABAAABCBA'*2 + 'ABCBAAB'
    diffs = [j for j,(x,y) in enumerate(zip(old,actual),1) if x != y]
    assert diffs == [21,22,28,29]
    print('first 37 blocks:', actual[:15], actual[15:30], actual[30:37])
    print('original-paper mismatched rows:', diffs)
    for row in (7,21,22,28,29,37):
        start, label, end = blocks[row-1]
        print('row', row, label, [n for n in hits if start <= n <= end])
    hitset = set(hits)
    assert 1078 not in hitset
    mismatch = next(n for n in range(1, 10001-793) if (n in hitset)!=(n+793 in hitset))
    assert mismatch == 1145 and 1938 in hitset
    print('first shift-793 indicator mismatch:', mismatch, mismatch+793)

    # Independent check by direct elliptic chord/tangent formulas, without alpha/L.
    # Exact rational P,2P,3P first, then enclose binary multiples on grid.
    assert P[1]**2 == P[0]*(P[0]**2+A*P[0]+D*D)
    assert ec_double(P)[0] == F(225,4)
    assert ec_double(T) == U
    assert ec_add(P,T) == (F(80,9), F(-160))
    pairs = [P, ec_double(P), ec_add(ec_double(P),P)]
    for point, expected in zip(pairs, [(6,25,29),(31320,104449,108121),(52039230474,283640722825,326369344541)]):
        s,t = normalized(point)
        b,c = sorted([abs(s+t)/2,abs(s-t)/2])
        a = lcm(b.denominator,c.denominator)
        assert (a,a*b,a*c) == expected
        print('exact triangle:', expected)
    ip = tuple(Interval(x) for x in P)
    points = {1: ip}
    direct_hits = []
    for n in range(1,1950):
        if n % 2 == 0:
            points[n] = ec_double(points[n//2])
        elif n > 1:
            points[n] = ec_add(points[n-1],ip)
        s,t = normalized(points[n])
        st = (s*t).abs()
        if st.hi < 1:
            direct_hits.append(n)
        else:
            assert st.lo > 1, n
        if n == 1078:
            assert F('1.08836') < st.lo <= st.hi < F('1.08837')
            print('direct |st| at n=1078:', st.show(30))
    assert direct_hits == [n for n in hits if n < 1950]
    print('all 1949 direct group-law classifications agree with rotation')
    print('PASS')


if __name__ == '__main__':
    verify()

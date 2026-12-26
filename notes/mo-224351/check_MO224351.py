"""MO224351: independent exact checks and numerical tests. Python 3.11+, stdlib.
Run with python check_MO224351.py. Decimal calculations are not interval proofs.
"""
from decimal import Decimal as D, getcontext
from itertools import permutations
from math import comb, factorial, prod

getcontext().prec = 60
PI = D('3.14159265358979323846264338327950288419716939937510582097494459')
C = D(2).sqrt()


def rows(n):
    row = [1]
    yield row
    for i in range(1, n + 1):
        row = [1] + [(k + 1) * (row[k] if k < len(row) else 0)
                     + (i + 1 - 2*k) * row[k-1] for k in range(1, i//2+1)]
        yield row


def brute(n):
    """Direct simsun definition: every restriction to [j] avoids double descents."""
    counts = [0] * (n//2 + 1)
    for w in permutations(range(1, n+1)):
        for j in range(n, 2, -1):
            u = [x for x in w if x <= j]
            if any(x > y > z for x, y, z in zip(u, u[1:], u[2:])):
                break
        else:
            counts[sum(x > y for x, y in zip(w, w[1:]))] += 1
    return counts


def weighted(row):
    # Work backward from (-1)!! = 1.
    moment, total = 1, 0
    for j, v in enumerate(reversed(row)):
        total += v * moment
        moment *= 2*j+1
    return total


def explicit(p):
    """No simsun recurrence. Compute j! S(2p+1,j) by inclusion-exclusion."""
    moments = [prod(range(1, 2*i, 2)) for i in range(p+1)]
    W = [sum(comb(p-k, i) * (-2)**(p-k-i) * moments[k+i]
             for i in range(p-k+1)) for k in range(p+1)]
    ans = 0
    for j in range(1, 2*p+2):
        onto = sum((-1)**(j-i)*comb(j, i)*i**(2*p+1) for i in range(j+1))
        inner = sum(comb(j-1, 2*k)*W[k] for k in range((j-1)//2+1))
        ans += (-1)**(j-1) * (1 << (2*p+1-j)) * onto * inner
    value, rem = divmod(ans, 1 << (2*p))
    assert rem == 0
    return value


def ar(y):
    r = (y*y-2).sqrt()
    return ((y+r)/C).ln(), r


def saddle(M):
    # Solve in the hyperbolic coordinate a, not by differentiating in y.
    lo, hi = D('0.0001'), (D(M)*8).ln()
    for _ in range(185):
        u = (lo+hi)/2
        v = (2*u).exp()
        if M*((v+1)/(v-1) - 1/u) > (v-1/v)/2:
            lo = u
        else:
            hi = u
    t = ((lo+hi)/2).exp()
    return (t+1/t)/C


def inverse(x):
    b = [1/x[0]]
    for k in range(1, len(x)):
        b.append(-sum(x[j]*b[k-j] for j in range(1, k+1))/x[0])
    return b


def log_series(x):
    inv = inverse(x)
    return [x[0].ln()] + [sum(j*x[j]*inv[i-j] for j in range(1, i+1))/i
                          for i in range(1, len(x))]


def estimate(p):
    """Return logs of the leading term, corrected term and proven upper bound."""
    M = D(2*p+2)
    m = saddle(M)
    a, r = ar(m)
    # Taylor series in y-m through degree 4. Differentiate a via a'=1/r.
    R = [r]
    for k, v in enumerate([2*m, D(1), D(0), D(0)], 1):
        R.append((v-sum(R[i]*R[k-i] for i in range(1, k)))/(2*r))
    A = [a] + [v/(j+1) for j, v in enumerate(inverse(R)[:4])]
    g = [x-y for x, y in zip(log_series(R), log_series(A))]
    assert abs(M*g[1]-m) < D('1e-45')
    B = 1-2*M*g[2]
    B_alt = (M*(2/r**2-1/a**2) + 2*(m*m-1))/r**2
    assert abs(B-B_alt) < D('1e-44') and B > 1
    phase = M*(r/(2*a)).ln() - m*m/2
    correction = 3*M*g[4]/B**2 + 15*(M*g[3])**2/(2*B**3)
    lf = D(factorial(2*p+1)).ln()
    leading = (4/B.sqrt()).ln() + lf + phase
    h = min(m-C, (6*M.ln()).sqrt())
    u, v = m-h, m+h
    av, rv = ar(v)
    beta = D(1)
    if u > C + D('1e-45'):
        au, ru = ar(u)
        beta += M*max(D(0), 1-u/(au*ru)-1/au**2)/rv**2
    eps = av**2/3 * (1+(PI/av)**2)**(-int(M/2-1))
    small = C * (-M/2*D(2).ln()-phase).exp()
    tail = 2*(-h*h/2).exp() * ((1+m)/h+1)
    bound = leading + ((B/(2*PI)).sqrt() *
                       (small + (1+eps)*(2*PI/beta).sqrt() + tail)).ln()
    return leading, leading+(1+correction).ln(), bound


def main():
    tests = {3, 4, 8, 16, 32, 64, 128, 256, 512, 1024}
    print("p   exact/leading   exact/corrected   upper/exact    M^2*(exact/corrected-1)")
    values = []
    for n, row in enumerate(rows(2*max(tests))):
        if n <= 8:
            assert brute(n) == row
        if n % 2:
            continue
        p = n//2
        if p > 64 and p not in tests:
            continue
        z = weighted(row)
        if p <= 64:
            assert explicit(p) == z
        if p < 10:
            values.append(z)
        if p in tests or 3 <= p <= 64:
            L, K, U = estimate(p)
            exact = D(z).ln()
            assert U >= exact
            if p in tests:
                a, b, c = (exact-L).exp(), (exact-K).exp(), (U-exact).exp()
                print(f"{p:4} {a:.11f}    {b:.11f}    {c:.8f}   {(2*p+2)**2*(b-1):.9f}")
    print("A_0 through A_9 =", values)
    print("PASS: brute n=0..8, exact p=0..64, bound p=3..64 and powers of 2 to 1024.")


if __name__ == '__main__':
    main()

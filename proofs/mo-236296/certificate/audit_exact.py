"""Independent exact check of all bounds obtained from core.c.

The C helper merely proposes R values and a terminal slope e. Here every
quadratic interval is checked exactly, without assuming anything about C
rounding. The terminal quartics are checked by Bernstein subdivision.
Run with no -O. No fixed-width arithmetic is used in the polynomial tests.
"""
from math import comb, lcm
import argparse
import concurrent.futures
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time
import numpy as np
import verify_high as vh
from verify_high import G, D, P, V, INF, ROOT

if not __debug__:
    raise RuntimeError("Run Python without -O.")

def pieces(p, h, unit):
    """Coefficients (a,b,c) for unit*u(t/D) = a*t*t + b*t + c, t>=0."""
    p = list(map(int, p))
    fac = unit // (2 * P * D * h)
    assert fac * (2 * P * D * h) == unit
    out = []
    acc = 0
    for j, s in enumerate(p):
        x = h * j
        a = fac * (p[j + 1] - s) if j + 1 < len(p) else 0
        b = 2 * h * fac * s - 2 * a * x
        c = acc - (a * x + b) * x
        out.append((a, b, c))
        acc = (a * (x + h) + b) * (x + h) + c
    return out

def positive_bernstein(b, depth=48):
    """Control points can be rescaled by one common positive integer."""
    if min(b) >= 0:
        return True
    if b[0] < 0 or b[-1] < 0 or not depth:
        return False
    left, right = [], []
    while b:
        left.append(b[0] << (len(b) - 1))
        right.append(b[-1] << (len(b) - 1))
        b = [x + y for x, y in zip(b, b[1:])]
    return (positive_bernstein(left, depth - 1) and
            positive_bernstein(right[::-1], depth - 1))

def quartic(coeff, a, b):
    """Check a polynomial in increasing powers on [a,b]. Degree <= 4."""
    c = [sum(coeff[j] * comb(j, k) * a**(j-k)
             for j in range(k, 5)) * (b-a)**k for k in range(5)]
    bern = [sum(c[k] * comb(i, k) * (12 // comb(4, k))
                for k in range(i+1)) for i in range(5)]
    assert positive_bernstein(bern), (coeff, a, b)

def check_endpoint(d, a0, e):
    slopes = d['P'].tolist()
    for side in range(2):
        h = int(d['step'][0])
        unit = lcm(2 * P * D * h, G)
        part = pieces(slopes[side][0], h, unit)
        for j, (u, v, w) in enumerate(part):
            # a0 + u_0(x) - x is constant on the final ray.
            quartic([w + a0 * (unit // G), v - unit // D, u, 0, 0],
                    j * h, (j + 1) * h)
        assert u == 0 and v == unit // D
        h = int(d['step'][-1])
        unit = lcm(2 * P * D * h, 16384 * D**4, G * D)
        part = pieces(slopes[side][-1], h, unit)
        assert e >= 0
        for j, (u, v, w) in enumerate(part):
            a = j * h
            b = max(a+h, 16*D) if j == len(part) - 1 else a+h
            # e x + F_16(x) - u_K(x).
            lin = e * (unit // (G * D)) - v
            if a < 16*D:
                quartic([-w, lin, -u, 0, unit // (16384 * D**4)],
                        a, min(b, 16*D))
            if b > 16*D:
                quartic([-w - 12 * unit, lin + unit // D, -u, 0, 0],
                        max(a, 16*D), b)
        assert u == 0 and v == unit // D

def nonnegative(a, b, c):
    # q(t) = a(1-t) + bt - c t(1-t), 0 <= t <= 1.
    if a < 0 or b < 0 or (c > a+b and (c-a-b)**2 > 4*a*b):
        raise ArithmeticError(('Negative quadratic or discrepancy', a, b, c))

def stage(d, i, j, x, triples, R, ylist, wlist):
    h, hh = map(int, d['step'][j:j+2])
    tau, m = int(d['tau'][j]), int(d['m'])
    H, center = int(d['H'][j]), int(d['lambda'][i])
    p = d['P']
    unit = lcm(2 * P * D * h, 2 * P * D * hh, V * P) * tau * max(m, 1)
    u = pieces(p[i, j], h, unit)
    neg = pieces(p[1-i, j], h, unit)
    v = pieces(p[i, j+1], hh, unit)
    J = len(u)-1
    # For z=t-Y, choose piece j=floor(z/h), clamped to [-J-1,J].
    shift = ([(a, -b, c) for a,b,c in reversed(neg)] + u)
    shift = [(a * D**2, b * D**2, c * D**2) for a,b,c in shift]
    data = []
    for t, (b, delta, c) in zip(x, triples, strict=True):
        A, B, C = u[min(J, t//h)]
        A1, B1, C1 = v[min(J, t//hh)]
        f, g = (A*t+B)*t+C, (A1*t+B1)*t+C1
        tang = (2*A*t+B)*D + delta * (unit//V)
        fee = c * (unit//V)
        e = (f-g)*D//tau - tang - H*(unit//V) + (fee*D//m if m else 0)
        # At a finite nonzero y, gap*unit*Y^2, with the shifted term
        # temporarily removed, is (R*unit-e + b*(w-center))*Y^2
        # + (f+fee)*D^2 - tang*D*Y. Its leading coefficient in t
        # equals A*D^2 - (A-A1)*D*Y^2/tau on this mesh interval.
        data.append((t, e, b*(unit//(V*P)), (f+fee)*D**2, tang*D,
                     A*D**2, (A-A1)*D//tau))
    count = 0
    for num, (y, w0, r) in enumerate(zip(ylist, wlist, R, strict=True)):
        w = w0 - center
        limit = max(r, 0) * (unit//G)
        if not y or abs(y)==INF:
            if not y and m:
                continue
            for left, right in zip(data, data[1:]):
                l, e, b, _, _, A, diff = left
                t, f, beta = right[:3]
                # For y -> 0 the quotient limit contributes u''/2.
                L = limit - (0 if y else A)
                nonnegative(L-e+b*w, L-f+beta*w, -diff*(t-l)**2)
                count += 1
            if num == 0:
                assert limit-data[0][1]+data[0][2]*w >= neg[0][0]*D**2
            continue
        y2 = y*y
        l, e, b, c, d1, A, diff = data[0]
        left = (limit-e+b*w)*y2+c-d1*y
        k = min(J, max(-J-1, (-y)//h))
        a, b0, c0 = shift[k+J+1]
        value = left - ((-a*y + b0)*(-y) + c0)
        cut = y+(k+1)*h
        for t, e, b, c, d1, A1, diff1 in data[1:]:
            right = (limit-e+b*w)*y2+c-d1*y
            lead = A-diff*y2
            z = t-y
            if k < J and cut <= t:
                # There may be several translated knots in one mesh interval.
                width = t-l
                pos, val = l, width*value
                while k < J and cut <= t:
                    offset = cut-l
                    mid = (left*(t-cut) + right*offset
                           + width*lead*offset*(cut-t)
                           - width*((a*(cut-y)+b0)*(cut-y)+c0))
                    nonnegative(val, mid, width*(lead-a)*(cut-pos)**2)
                    count += 1
                    pos, val = cut, mid
                    k += 1
                    cut += h
                    a, b0, c0 = shift[k+J+1]
                new = right-((a*z+b0)*z+c0)
                nonnegative(val, width*new, width*(lead-a)*(t-pos)**2)
            else:
                new = right-((a*z+b0)*z+c0)
                nonnegative(value, new, (lead-a)*(t-l)**2)
            count += 1
            l, left, value, A, diff = t, right, new, A1, diff1
    return count

def audit_one(d):
    R = vh.stages(d, 32)
    assert R.max() <= 64*G
    a0 = int(vh.calcA(d))
    e = int(vh.calcE(d))
    check_endpoint(d, a0, e)
    X = vh.mesh(d)
    y, w = (a.tolist() for a in vh.shock(32))
    total = 0
    for i in range(2):
        offset = 0
        for j, xx in enumerate(X):
            n = len(xx)
            data = d['b'][i,offset:offset+n].tolist()
            total += stage(d, i, j, xx.tolist(), data,
                           R[i,j].tolist(), y, w)
            offset += n
        assert offset == d['b'].shape[1]
    # Feed exactly the verified proposal back into the remaining calculations.
    s = vh.err_charge(d, R, 32)
    t = d['tau']
    init = a0 + e + vh.divup(int(t @ (s+vh.divup(d['H'], V//G))), D)
    g = np.array([vh.abel_cost(row, t) + vh.charge(32, int(t.min())) for row in R])
    assert 0 <= init < 4096*G and vh.between(g, 0, 1025*G)
    return total, init, g

def run(band, executor):
    path = ROOT / ('band%d' % band)
    with np.load(path.with_suffix('.npz'), allow_pickle=False) as f:
        assert all(f[k].dtype.kind == 'i' for k in f)
        z = {k: np.ascontiguousarray(f[k], dtype=vh.I) for k in f}
    size = vh.constraints(z, band)
    data = [vh.unpack(z, r) for r in range(size)]
    results = executor.map(audit_one, data) if executor else map(audit_one, data)
    total = 0
    basis = []
    for r, (count, init, g) in enumerate(results):
        total += count
        d = data[r]
        d.update(init=init, g=g)
        mirror = d.copy()
        for key in ('lambda', 'P', 'b', 'g'):
            mirror[key] = d[key][::-1]
        basis.extend(((d, 0), (mirror, 0)))
        print('exact band',band,'witness',r+1,'of',size,'intervals',count,flush=True)
    obj = vh.json.loads(path.with_suffix('.json').read_text('utf8'))
    stats = vh.chart(basis, obj)
    print('exact band',band,'total',total,stats,flush=True)
    assert stats['largest_triangle'] <= 999000000
    return total, stats['largest_triangle']

def main():
    arg = argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--cc')
    arg.add_argument('--workers', type=int, default=1)
    arg.add_argument('--band', type=int, choices=range(5))
    args = arg.parse_args()
    cc = args.cc or os.environ.get('CC') or shutil.which('clang') or shutil.which('gcc')
    if not cc:
        raise RuntimeError('Specify --cc /path/to/clang or gcc.')
    jobs = range(5) if args.band is None else [args.band]
    start = time.monotonic()
    with tempfile.TemporaryDirectory(prefix='walkaudit_') as td:
        lib = Path(td)/('core.dll' if sys.platform == 'win32' else 'core.so')
        flags = ['-std=c11', '-O3', '-shared']
        if sys.platform != 'win32':
            flags.append('-fPIC')
        subprocess.run([cc, *flags, str(ROOT/'core.c'), '-o', str(lib)], check=True)
        if args.workers > 1:
            with concurrent.futures.ProcessPoolExecutor(
                 max_workers=args.workers, initializer=vh.load_core, initargs=(lib,)) as pool:
                results = [run(idx, pool) for idx in jobs]
        else:
            vh.load_core(lib)
            try:
                results = [run(idx, None) for idx in jobs]
            finally:
                if sys.platform == 'win32':
                    import _ctypes
                    _ctypes.FreeLibrary(vh.dll._handle)
    print('exactly audited', sum(r[0] for r in results),
          'interval tests, largest upper x 10^9', max(r[1] for r in results),
          'elapsed s', round(time.monotonic() - start, 2))

if __name__ == '__main__':
    main()

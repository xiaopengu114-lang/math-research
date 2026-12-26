"""Self-contained exact verifier for MO 236296, 0 < m <= 2/5.

Only the Python 3.10+ standard library. No C helper, floating-point tests,
optimizer, network access, or trusted values of the intermediate maxima.
Run without -O. Use --workers 4 or another suitable number to parallelize.
"""
import argparse
import ast
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache
import json
from math import comb, isqrt, lcm, prod
from pathlib import Path
import struct
import time
from zipfile import ZipFile

if not __debug__:
    raise RuntimeError("Do not disable assertions.")

ROOT = Path(__file__).resolve().parent
D, P, G, MIX = 2**20, 2**24, 2**28, 2**18
N = 32
EDGES = (0, 7, 16, 26, 34, 40)
LIMIT = F(999, 1000)

def ceil(x):
    return -(-x.numerator // x.denominator)

def up(a, b):
    return -(-a // b)

def read_table(raw):
    """Read a C-order signed 64-bit NumPy array without importing NumPy."""
    assert raw[:8] == b'\x93NUMPY\x01\x00'
    off = 10 + int.from_bytes(raw[8:10], 'little')
    head = ast.literal_eval(raw[10:off].decode('ascii').strip())
    assert head['descr'] == '<i8' and head['fortran_order'] is False
    shape = head['shape']
    assert all(type(s) is int and 1 <= s for s in shape)
    assert len(raw) == off + 8 * prod(shape)
    vals = struct.unpack_from('<%dq' % prod(shape), raw, off)
    if not shape:
        return vals[0]
    for n in reversed(shape[1:]):
        vals = [vals[i:i+n] for i in range(0, len(vals), n)]
    return vals

def ints(seq, n, lo, hi):
    assert len(seq) == n and all(type(v) is int and lo <= v <= hi for v in seq)

def grid(J, h, hh, n):
    # A mesh containing both sets of knots. Integer coordinates in units D.
    r, total = J*h, J*hh
    k = max(1, up((total-r)*n, h))
    x = ({j*h//n for j in range(J*n+1)}
         | {j*hh for j in range(J+1)}
         | {r+j*(total-r)//k for j in range(k+1)})
    assert all(j*h in x and j*hh in x for j in range(J+1))
    assert min(x) == 0 and max(x) == total
    return sorted(x)

def load_band(i):
    path = ROOT / ('band%d' % i)
    with ZipFile(path.with_suffix('.npz')) as f:
        data = {name[:-4]:read_table(f.read(name)) for name in f.namelist()}
    obj = json.loads(path.with_suffix('.json').read_text('utf8'))
    m, tau, h, ns = (data[s] for s in ('m', 'tau', 'step', 'ns'))
    assert m == EDGES[i]*D//100
    K = len(tau)
    assert 1 <= K <= 40 and min(tau)*100 >= EDGES[i+1]*D
    assert min(tau)*1000 <= 401*D
    ints(h, K+1, D//128, 2*D)
    ints(ns, K, 1, 64)
    assert h == tuple(sorted(h))
    J = len(data['P'][0][0][0])-1
    assert 1 <= J <= 32 and J*h[-1] <= 32*D
    X = [grid(J, h[j], h[j+1], ns[j]) for j in range(K)]
    size = sum(map(len, X))
    items = []
    for level, H, B, p in zip(*(data[k] for k in ('lambda','H','B','P')), strict=True):
        ints(level, 2, 0, P)
        ints(H, K, 0, 32*G)
        assert len(p) == len(B) == 2
        for i0 in range(2):
            assert len(p[i0]) == K+1 and len(B[i0]) == size
            for row in p[i0]:
                ints(row, J+1, -P, P)
                assert row[-1] == P
            for b,d,c in B[i0]:
                assert abs(b)<=16*D and abs(d)<=4*P and 0<=c<=4*G
                assert m or d==c==0
        assert all(p[0][j][0]+p[1][j][0]==0 for j in range(K))
        items.append((p, H, B, level))
    assert items
    return (m, tau, h, X), items, obj

def pieces(p, h, unit):
    """Integer polynomials for unit*u(t/D) on one half-axis."""
    assert unit % (2*D*P*h) == 0
    factor = unit // (2*D*P*h)
    slope_unit = unit // (D*P)
    out = []
    val = 0
    for j, s in enumerate(p):
        t = j*h
        a = (p[j+1]-s)*factor if j+1 < len(p) else 0
        b = s*slope_unit - 2*a*t
        c = val - (a*t+b)*t
        out.append((a, b, c))
        val += h*(s*slope_unit + a*h)
    return out

def bernstein(b, depth=40):
    """Certify nonnegativity from Bernstein coefficients, bisecting as needed."""
    if min(b) >= 0:
        return True
    if min(b[0], b[-1]) < 0 or depth == 0:
        return False
    left, right = [], []
    while b:
        left.append(b[0] << (len(b) - 1))
        right.append(b[-1] << (len(b) - 1))
        b = [x+y for x,y in zip(b, b[1:])]
    return bernstein(left, depth-1) and bernstein(right[::-1], depth-1)

def quartic(c, a, b):
    # First substitute a+(b-a)*t, then convert to degree-4 Bernstein form.
    v = [sum(c[j]*comb(j,k)*a**(j-k) for j in range(k,5))*(b-a)**k
         for k in range(5)]
    return bernstein([sum(v[k]*comb(i,k)*(12//comb(4,k)) for k in range(i+1))
                      for i in range(5)])

def terminal(p, h):
    unit = lcm(2*D*P*h, G*D, 16384*D**4)
    arcs = [pieces(arm[-1], h, unit) for arm in p]
    def valid(e):
        for arc in arcs:
            for j, (a,b,c) in enumerate(arc):
                l = j*h
                r = max(l+h,16*D) if j+1==len(arc) else l+h
                z = e*(unit//(G*D))-b
                if l < 16*D and not quartic((-c,z,-a,0,unit//(16384*D**4)),
                                            l,min(16*D,r)):
                    return False
                if r > 16*D and not quartic((-c-12*unit,z+unit//D,-a,0,0),
                                            max(l,16*D),r):
                    return False
            # The remaining ray has slope e >= 0.
            assert a == 0 and b == unit//D
        return True
    lo, hi = -1, G
    assert valid(hi)
    while hi-lo > 1:
        mid = (hi+lo)//2
        if valid(mid):
            hi = mid
        else:
            lo = mid
    return hi

def peak(best, a, b, c, unit):
    """Raise best so that unit*best >= a(1-t)+bt+c*t(1-t), 0 <= t <= 1."""
    left, right = best*unit-a, best*unit-b
    if left >= 0 and right >= 0:
        if c <= left+right or (c-left-right)**2 <= 4*left*right:
            return best
    z = c - abs(a-b)
    if z <= 0:
        return max(best, up(max(a,b), unit))
    return max(best, up(4*c*max(a,b)+z*z, 4*c*unit))

@lru_cache(maxsize=1)
def shock():
    y = [2**k * (N+j) * (D//(1024*N)) for k in range(23)
         for j in range(N)] + [8192*D]
    assert y[0] == D//1024 and y[-1] == D*8192
    w = [(P<<40)//((1<<40)+isqrt((t**3 << 80)//(2*D)**3)) for t in y]
    assert all(0 <= v <= P for v in w)
    # One common infinity, ordinary positive and ordinary negative nodes.
    return y + [-t for t in y] + [None], w+w+[0]

def stage(geom, item, side, j, triples):
    m, tau, h, X = geom
    p, H, _, level = item
    t0, a0, a1 = tau[j], h[j], h[j+1]
    unit = lcm(2*D*P*a0, 2*D*P*a1, G)*t0*max(1,m)
    assert unit % G == 0
    one = unit//G
    u = pieces(p[side][j], a0, unit)
    other = pieces(p[1-side][j], a0, unit)
    v = pieces(p[side][j+1], a1, unit)
    J = len(u)-1
    # Polynomial in z=t-Y for D^2 * unit * u((t-Y)/D).
    reflected = [(a,-b,c) for a,b,c in reversed(other)]
    shifted = [(a*D**2,b*D**2,c*D**2) for a,b,c in reflected+u]
    data = []
    for t, (b,d,c) in zip(X[j], triples, strict=True):
        a, q, r = u[min(J,t//a0)]
        a2, q2, r2 = v[min(J,t//a1)]
        U, V = (a*t+q)*t+r, (a2*t+q2)*t+r2
        tang = (2*a*t+q)*D + d*(unit//P)
        price = c*one
        f = (U-V)*D//t0 - tang - H[j]*one + (price*D//m if m else 0)
        # Excluding the shifted term, at any mesh node the numerator
        # of D_j^i, multiplied by unit*Y^2, is
        # (f-s*(w-level))*Y^2 + g + k*Y.
        # Its negative quadratic coefficient on the right is A - C*Y^2.
        data.append((t, f, b*(unit//(D*P)), -(U+price)*D**2,
                     tang*D, a*D**2, (a-a2)*D//t0))
    ys, ws = shock()
    result = []
    for y, w0 in zip(ys, ws):
        w = w0-level[side]
        best = 0
        if y is None:
            for left, right in zip(data, data[1:]):
                l, f, s, _, _, _, C = left
                t, g, b = right[:3]
                best = peak(best, f-s*w, g-b*w, -C*(t-l)**2, one)
            result.append(best)
            continue
        y2 = y*y
        denom = one*y2
        l, f, s, g, e, A, C = data[0]
        left = (f-s*w)*y2+g+e*y
        k = min(J, max(-J-1, (-y)//a0))
        a, b, c = shifted[k+J+1]
        val = left + ((-a*y+b)*(-y)+c)
        cut = y+(k+1)*a0
        for t, f, s, g, e, A1, C1 in data[1:]:
            right = (f-s*w)*y2+g+e*y
            lead = A-C*y2
            z = t-y
            if k < J and cut <= t:
                # Interpolate only the unshifted polynomial, which has
                # known curvature. Multiply by width for exact division.
                width = t-l
                pos, old = l, width*val
                while k < J and cut <= t:
                    mid = (left*(t-cut) + right*(cut-l)
                           + width*lead*(cut-l)*(t-cut)
                           + width*((a*(cut-y)+b)*(cut-y)+c))
                    best = peak(best, old, mid, width*(lead-a)*(cut-pos)**2,
                                width*denom)
                    pos, old = cut, mid
                    k += 1
                    cut += a0
                    a, b, c = shifted[k+J+1]
                new = right+((a*z+b)*z+c)
                best = peak(best, old, width*new, width*(lead-a)*(t-pos)**2,
                            width*denom)
            else:
                new = right+((a*z+b)*z+c)
                best = peak(best, val, new, (lead-a)*(t-l)**2, denom)
            l, left, val, A, C = t, right, new, A1, C1
        result.append(best)
    if not m:
        # At x=0 the opposite arm is entered only for positive y.
        w = ws[0]-level[side]
        across = up(data[0][1]-data[0][2]*w+other[0][0]*D**2, one)
        small = 0
        for left, right in zip(data, data[1:]):
            l, f, s, _, _, A, C = left
            t, g, b = right[:3]
            small = peak(small, f-s*w+A, g-b*w+A, -C*(t-l)**2, one)
        result[0] = max(result[0], small, across)
        result[len(ys)//2] = max(result[len(ys)//2], small)
    return result

def log_upper(x):
    # x>=1 rational. log u = 2*atanh((u-1)/(u+1)), u in [1,2].
    def small(u):
        r = (u-1)/(u+1)
        assert 0 <= r <= F(1,3)
        return (2*sum(r**(2*k+1)/(2*k+1) for k in range(12))
                + 2*r**25/(25*(1-r*r)))
    k = (x.numerator//x.denominator).bit_length()-1
    return k*small(F(2)) + small(x/(1<<k))

@lru_cache(maxsize=None)
def tail(mbar):
    ys, _ = shock()
    B = 16
    t0 = F(8,9)
    data = []
    for y in ys[:len(ys)//2]:
        v = F(y,D)
        r = 1+v
        root = F(isqrt((r.numerator << 100)//r.denominator)+1, 1<<50)
        L = F(4,9)*(r*root+1+3*v/2)
        if v <= B:
            a = v*v/4+L
            T, t1, t2 = a/B**3, a/(2*B**2), a/(3*B**3)
        else:
            c = (L-t0)/v**3
            T = 1/v - 3*B/(4*v*v) + t0/B**3 + c
            t1 = F(3,4)-B/v+3*B*B/(8*v*v)+t0/(2*B**2)+c*(3*v/2-B)
            t2 = ((1/v+c)*log_upper(v/B)-3*(v-B)/(4*v*v)
                  + t0/(3*B**3)+(v*v/4+L-t0)/(3*v**3))
        cost = (1+F(mbar,2*D))*T+F(3,8)*(t1+F(7,4)*t2)
        if v >= B:
            cost += F(1,16*N*N)
        if v == 8192:
            cost = max(cost, F(288,1000))
        data.append(ceil(cost*G))
    return data+data+[data[-1]]

def occupation(r, tau):
    # Minimum layer cost, in units 2D for each interval between heights.
    total = last = 0
    for z in sorted(set(r)):
        if z:
            x, y = 0, D
            for a, b in zip(r, tau):
                x, y = (min(x, y+D)+(2*b if a>=z else 0), min(x+D, y)+b)
            total += (z-last)*min(x, y+D)
            last = z
    return up(total, 2*D)

def evaluate(job):
    geom, item = job
    m, tau, h, X = geom
    p, H, B, level = item
    R = [[], []]
    offset = 0
    value = F(terminal(p, h[-1]), G)
    for j, t in enumerate(tau):
        delta = [b-a for arm in p for a,b in zip(arm[j], arm[j][1:])]
        plus = F(max(0,max(delta))*D, h[j]*P)
        minus = F(-min(0,min(delta))*D, h[j]*P)
        A = max(F(h[j]*sum(2*P-a-b for a,b in zip(arm[j], arm[j][1:])),2*D*P)
                for arm in p)
        if j==0:
            value += A
        n = len(X[j])
        rows = [b[offset:offset+n] for b in B]
        offset += n
        for i in range(2):
            R[i].append(stage(geom,item,i,j,rows[i]))
        error = max((plus+minus)/(8*N*N), F(144,4*8192**2))
        if m:
            b, d, c = (max(map(abs,col)) for col in zip(*(rows[0]+rows[1])))
            Z = max(r[j][k] for r in R for k in (0,len(r[j])//2))
            M = minus/2 + 1 + F(d,P) + F(b,D) + A*D/t + F(H[j]+Z,G)
            error += max(F(c,4*N*N*G), M/(4*1024**2))*D/m
        value += error*t/D
    prices = [[f+occupation(r,tau) for f,r in zip(tail(min(tau)),zip(*arm),strict=True)]
              for arm in R]
    return ceil(value*G), prices

def premium(m, g, p, coeff):
    """A valid integral intercept in G units. g is rounded upwards."""
    t,d,c = coeff
    assert 2048*c >= abs(d) and (m or c == d == 0)
    ys, w = shock()
    candidates = []
    for a, y, b in zip(g, ys, w, strict=True):
        cost = a - t*(b-p)//P
        if y is not None and m:
            cost -= (d*D)//y + (c*(4*N*N-1)*D*D)//(4*N*N*y*y)
        candidates.append(cost)
    return max(candidates) + d + (up(c*D,m) + up(c,4*8192**2) if m else 0)

def domain(m):
    if not m:
        return 0, P
    # Dual coefficients are specified in P units.
    d,c,k,lo,hi = {
        73400:  (2300597, 79356, 37179, 17, 245),
        167772: (5110890,397516,154599, 39, 236),
        272629: (7902887,969490,326143, 62, 228),
        356515: (9983048,1574816,510162,80,222)
    }[m]
    unit = G//P
    v = [a*unit for a in shock()[1]]
    lower = -premium(m, [-a for a in v], 0, (0,-d*unit,c*unit))
    upper = premium(m, v, 0, (0,0,k*unit))
    assert lower*256 >= lo*G and upper*256 <= hi*G
    return lo*(P//256), hi*(P//256)

SCALE = MIX*D*P
def supporting(x, f):
    """Produce a nonnegative affine majorant of the data and evaluate at 1.
    Costs are in SCALE units at the input, G units (rounded up) at output.
    """
    best = max(f)
    if x[f.index(best)] <= D:
        return up(best*G,SCALE)
    hull = []
    for a,b in zip(x,f,strict=True):
        while len(hull) >= 2:
            l,u = hull[-2]
            r,v = hull[-1]
            if (v-u)*(a-r) > (b-v)*(r-l):
                break
            hull.pop()
        hull.append((a,b))
    k = next(k for k,(a,b) in enumerate(hull) if a >= D)
    l,u = hull[k-1]
    r,v = hull[k]
    slope, den = v-u, r-l
    intercept = u*den-l*slope
    assert intercept >= 0 and slope >= 0 and den > 0
    assert all(intercept+slope*a >= b*den for a,b in zip(x,f,strict=True))
    return up((intercept+D*slope)*G, den*SCALE)

def allowance(geom, f):
    _, tau, _, X = geom
    value = off = 0
    for t,x in zip(tau,X):
        value += t*supporting(x,f[off:off+len(x)])
        off += len(x)
    assert off == len(f)
    return up(value,D)

def vertex(geom, basis, pos, terms, coeff):
    m,tau,_,X = geom
    assert len(coeff)==2
    for row in coeff:
        ints(row, 3, -4*G, 4*G)
    assert all(type(q) is int and 0<=q<len(basis) and type(z) is int and z>0
               for q,z in terms)
    assert sum(z for q,z in terms)==MIX
    T = sum(map(len,X))
    bmix = []
    maxcost = [0]*T
    k = up(sum(z*basis[q][0] for q,z in terms), MIX)
    for i in range(2):
        state = [0]*T
        mix = [0]*T
        prices = [0]*len(shock()[0])
        for q,z in terms:
            _, raw, H, B, level = basis[q]
            off = 0
            rows = B[i]
            delta = pos[i]-level[i]
            for h,x in zip(H,X,strict=True):
                const = h*(D*P//G)
                for j in range(off,off+len(x)):
                    b = rows[j][0]
                    mix[j] += z*b
                    state[j] += z*(const+b*delta)
                off += len(x)
            for j,a in enumerate(raw[i]):
                prices[j] += z*a
        maxcost = list(map(max,maxcost,state))
        bmix.append(mix)
        k += premium(m, [up(u,MIX) for u in prices],pos[i],coeff[i])
    return k+allowance(geom,maxcost), pos, bmix, [row[0] for row in coeff]

def edge(geom, first, second):
    _,p,b,t = first
    _,q,c,s = second
    a, d = q[0]-p[0], q[1]-p[1]
    linear = up((t[0]-s[0])*a+(t[1]-s[1])*d,P)
    f = [max(0,(l-r)*a,(x-y)*d) for l,r,x,y in zip(b[0],c[0],b[1],c[1], strict=True)]
    return linear + allowance(geom, f)

def triangle(u,v,w,h,g,f):
    # Objective = sum vertex_i theta_i + h theta_0 theta_1
    #             + g theta_0 theta_2 + f theta_1 theta_2.
    vals = [u,v,w]
    for a,b,k in ((u,v,h),(u,w,g),(v,w,f)):
        if k > abs(a-b):
            vals.append(a+F((b-a+k)**2,4*k))
    a,b,c = v-u+h, w-u+g, f-h-g
    det = 4*h*g-c*c
    if det:
        x,y = F(2*g*a+c*b,det), F(2*h*b+c*a,det)
        if x>=0 and y>=0 and x+y<=1:
            vals.append(u + a*x + b*y - h*x*x - g*y*y + c*x*y)
    return F(max(vals))

def boundary(pts, faces, lo, hi):
    assert len(pts)==len(set(pts))
    edges = Counter()
    area = 0
    for face in faces:
        ints(face, 3, 0, len(pts)-1)
        a,b,c = face
        x,y = pts[a]
        u,v = pts[b]
        r,s = pts[c]
        det = (u-x)*(s-y)-(v-y)*(r-x)
        assert det>0
        area += det
        for j,k in ((a,b),(b,c),(c,a)):
            edges[j,k] += 1
            edges[k,j] -= 1
    assert area==(hi-lo)**2
    paths = [[],[],[]]
    for (j,k),n in edges.items():
        if n<=0:
            continue
        assert n==1
        (x,y),(u,v) = pts[j],pts[k]
        if x==y and u==v:
            paths[0].append((x,u))
        elif y==v==hi:
            paths[1].append((u,x))
        else:
            assert x==u==lo
            paths[2].append((v,y))
    for path in paths:
        current = lo
        for a,b in sorted(path):
            assert current==a and a<b
            current = b
        assert current==hi

def check(i, pool):
    geom, items, obj = load_band(i)
    lo, hi = domain(geom[0])
    vertices, faces = obj['vertices'], obj['triangles']
    pts = []
    for pos, terms, coeff in vertices:
        ints(pos,2,lo,hi)
        assert pos[0]<=pos[1]
        pts.append(tuple(pos))
    boundary(pts,faces,lo,hi)
    pairs = [(geom,item) for item in items]
    results = pool.map(evaluate,pairs) if pool else map(evaluate,pairs)
    basis = []
    for r, (cost,prices) in enumerate(results):
        _, H, B, level = items[r]
        basis.append((cost, prices, H, B, level))
        basis.append((cost, prices[::-1], H, B[::-1], level[::-1]))
        print('band',i,'witness',r+1,'of',len(items),flush=True)
    vals = [vertex(geom,basis,*v) for v in vertices]
    @lru_cache(None)
    def directed(a,b):
        return edge(geom, vals[a], vals[b])
    def pair(a,b):
        return directed(min(a,b),max(a,b))
    bounds = [triangle(vals[a][0], vals[b][0], vals[c][0],
                       pair(a,b),pair(a,c),pair(b,c)) for a,b,c in faces]
    worst = max(bounds)/G
    print('rational', i, dict(bases=len(items),vertices=len(vals),triangles=len(faces),
          largest_vertex=up(max(q[0] for q in vals)*10**9,G),
          largest_triangle=ceil(worst*10**9),
          worst_face=faces[bounds.index(max(bounds))]),flush=True)
    assert worst <= LIMIT
    return worst

def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument('--workers',type=int,default=1)
    args.add_argument('--band',type=int,choices=range(5),nargs='+')
    opt = args.parse_args()
    jobs = opt.band or list(range(5))
    start = time.monotonic()
    if opt.workers>1:
        with ProcessPoolExecutor(max_workers=opt.workers) as pool:
            costs = [check(i,pool) for i in jobs]
    else:
        costs = [check(i,None) for i in jobs]
    print('rational verification',jobs,'upper x 10^9',ceil(max(costs)*10**9),
          'elapsed s',round(time.monotonic()-start,1),flush=True)

if __name__=='__main__':
    main()

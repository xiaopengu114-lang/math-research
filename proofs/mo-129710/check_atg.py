"""python check_atg.py   (numpy, sympy, mpmath)
Exact algebra checks, followed by a numerical consistency test.
No numerical test here certifies a claim of transcendence.
"""
import sympy as sp
import numpy as np
import mpmath as mp


def symbolic_checks():
    r = sp.Symbol('r')
    D = sp.eye(4)
    for j in range(3):
        D[j, j + 1] = -1
    C = (1-r)*sp.eye(4) + r*sp.ones(4)
    B = D*C*D.T
    b = 1-r
    assert B == sp.Matrix([[2*b,-b,0,0],[-b,2*b,-b,0],
                           [0,-b,2*b,-b],[0,0,-b,1]])
    assert sp.factor(B.det()/((2*b)**3) - (1+3*r)/8) == 0
    # In a standardized path matrix, w = cos(gamma).
    w = sp.Symbol('w')
    h = sp.Rational(1,2)
    G = sp.Matrix([[1,-h,0,0],[-h,1,-h,0],[0,-h,1,-w],[0,0,-w,1]])
    cov = G[:2,:2] - G[:2,2:]*G[2:,2:].inv()*G[2:,:2]
    rho2 = cov[0,1]**2 / (cov[0,0]*cov[1,1])
    assert sp.cancel((2*rho2-1).subs(w**2,(1-r)/2)+r/(1+2*r)) == 0
    t = sp.Symbol('t')
    angles = [36,45,60,72]
    exceptions = [sp.solve(45+90*t-a,t)[0] for a in angles]
    assert exceptions == [-sp.Rational(1,10),0,sp.Rational(1,6),sp.Rational(3,10)]
    print('Exact matrix and angle identities passed. Exceptions:', exceptions)


def chamber(t, n):
    # Gaussian orthant integral in simplex coordinates, with radius integrated out.
    w = np.cos(np.pi*(.25+t/2))
    G = np.array([[1,-.5,0,0],[-.5,1,-.5,0],[0,-.5,1,-w],[0,0,-w,1]])
    A = np.linalg.inv(G)
    x, wt = np.polynomial.legendre.leggauss(n)
    x, wt = (x+1)/2, wt/2
    v, z = np.meshgrid(x,x,indexing='ij')
    weights = np.outer(wt,wt)
    total = 0.
    for u, wu in zip(x,wt):
        y = np.stack([np.full_like(v,u),(1-u)*v,(1-u)*(1-v)*z,(1-u)*(1-v)*(1-z)])
        q = np.einsum('ijk,il,ljk->jk',y,A,y)
        total += wu*np.sum(weights*(1-u)**2*(1-v)/q**2)
    return total/(2*np.pi**2*np.sqrt(np.linalg.det(G)))


def run():
    symbolic_checks()
    mp.mp.dps = 48
    for a,b in [(-1,10),(-1,11),(-1,22),(0,1),(1,22),(1,12),(1,6),(3,10)]:
        t = mp.mpf(a)/b
        I = mp.quad(lambda s: mp.acos(mp.sin(s)/(1+2*mp.sin(s))),[0,mp.pi*t])/mp.pi**2
        expected = 1/mp.mpf(384)+(t-I)/16
        g = mp.pi*(mp.mpf(1)/4+t/2)
        def edge(x):
            z = mp.cos(x)**2
            return mp.acos(mp.sqrt((1-z)/(3-4*z)))
        path = 1/mp.mpf(384) + mp.quad(edge,[mp.pi/4,g])/(4*mp.pi**2)
        assert abs(path-expected)<mp.mpf('1e-43')
        errors = [abs(chamber(float(t),n)-float(expected)) for n in (48,80)]
        print(f'{a:2d}/{b:<2d} I={mp.nstr(I,22):25s}  |error|={errors[0]:.2e}, {errors[1]:.2e}')
        assert errors[-1] < 1e-12


if __name__ == '__main__':
    run()


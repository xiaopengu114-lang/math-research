"""Separate verification. Run with Python 3.11+ without -O. No imports from the original tests."""
from itertools import product
from decimal import Decimal as D, localcontext

def paper(p,q,a,b,r):
    H2twice=max(2*max(0,a-q,b-q)**2,a*a+b*b-2*q*q)
    return H2twice>=8*p*p or H2twice+2*r*r>=8*p*p+2*q*q

def direction(p,q,a,b,r):
    # The supremum of ||u+v||^2 compatible with the two remaining bounds.
    U=4*p*p-max(0,r*r-q*q)
    if U<=0:return False
    # Decide whether the two open intervals for 2 <u+v,w> intersect
    # at the limiting U. Strict slack allows moving just below U.
    lo=a*a-U-q*q
    hi=U+q*q-b*b
    return lo<hi and (lo<0 or lo*lo<4*U*q*q) and (hi>0 or hi*hi<4*U*q*q)

def run():
    n=outside=eq=0
    for p,q in product(range(1,8),repeat=2):
        for a,b,r in product(range(2*p+q+2),repeat=3):
            good=paper(p,q,a,b,r)
            violation=direction(p,q,a,b,r)
            assert good != violation,(p,q,a,b,r)
            n+=1
            outside+=violation
            if a==0 and r==b:
                assert good==(r*r>=2*p*p+q*r)
            if a==0 and b==2*p+q and r==0:
                assert good and not paper(10*p,10*q,0,10*b-1,0)
            if p==q and b==r:
                assert good==(a>=3*p or a*a+3*r*r>=12*p*p)
            if good and not paper(100*p,100*q,max(0,100*a-1),max(0,100*b-1),max(0,100*r-1)):
                eq+=1
    print('Exact integer grid:',n,'profiles,',outside,'strict obstructions,',n-outside,'inside,',eq,'sensitive to a 0.01 budget reduction.')
    # Separate check of the modular telescoping identity using scaled integer entries.
    tests=0
    for B,Q,k in product(range(4),range(1,4),range(1,6)):
        scale=1<<B
        modulus=1<<Q
        Y=[1,0,0,1]
        V=[a-modulus*b for a,b in zip(Y,[-2,0,1,3])]
        X=[1,-2,3,4]
        L=[scale*v-x for v,x in zip(V,X)]
        from math import prod
        for row in product(range(4),repeat=k):
            v=prod(V[i] for i in row)
            assert (prod(Y[i] for i in row)-v)%modulus==0
            target=scale**k*v-prod(L[i] for i in row)
            assert target==sum(prod(scale*V[i] for i in row[:j])*X[row[j]]*prod(L[i] for i in row[j+1:]) for j in range(k))
            tests+=1
    print('Telescoping and fixed-modulus checks:',tests,'entries.')
    with localcontext() as ctx:
        ctx.prec=60
        log2=lambda x:x.ln()/D(2).ln()
        k=D(1200); t=1/(1+k)
        A=24-log2(k); M=log2(2*D(1).exp()/t)
        assert A>=1+M
        lower=1-(3*(1+M)/(t*D(2).ln())).ln()/k
        exact=(((D(2)**(t*(1-M/A)))-1)/3)**(1/k)
        assert exact>=lower>D('0.9906')
        print('Error lower bounds at gap >=24: (15)',round(lower,12),'(14)',round(exact,12))
        g=D('3.5')-D('11.25').sqrt()
        assert round(g,6)==D('0.145898') and round(g/6,6)==D('0.024316')
        print('Gap at r=1.5:',round(g,12),'rate exponent:',round(g/6,12))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable Python assertions.')
    run()

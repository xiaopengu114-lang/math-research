# Finiteness for a fixed index in OEIS A245046

**Version 1 · 29 December 2026 · Proposed proof for review.** This AI-assisted draft uses the truncated Vojta inequality in [1]. The [Lean reduction](A245046.lean#L1113) checks the deduction from two explicit hypotheses. Neither hypothesis has yet been discharged in Lean.

**Theorem.** Fix an integer $n\ge1$, and let $F_0=0$, $F_1=1$, $F_{m+2}=F_{m+1}+F_m$. There are only finitely many positive integers $k$ outside the Fibonacci sequence for which
$$
k^2+F_n^2=F_iF_j,\qquad F_i\ne F_j.
$$

**Proof.** Put $B=F_n^2$, $K=\mathbb Q(\sqrt5)$ and $\alpha=(1+\sqrt5)/2$. We may assume $1\le i<j$. It suffices to handle each of the four choices of signs $a=(-1)^i$ and $b=(-1)^j$ separately. Binet's formula, with $X=\alpha^i$, $Y=\alpha^j$, gives
$$
G(X,Y)=(X^2-a)(Y^2-b)-5BXY=5XYk^2. \tag{1}
$$

We use the following rational-point case of [1]. For a smooth projective integral variety $V/K$, a reduced divisor $D$ with geometric simple normal crossings, an ample line bundle $A$, and $\epsilon>0$, there is a proper closed subset outside which
$$
h_{K_V+D}(P)\le N^{(1)}_S(D,P)+\epsilon h_A(P)+O(1)
\qquad(P\in V(K)). \tag{2}
$$
Heights are absolute logarithmic heights. The discriminant term is constant since $K$ is fixed. Each prime of contact outside a fixed finite set contributes $\log\mathrm N\mathfrak p/[K:\mathbb Q]$ once. Enlarging that set changes the bound by at most a constant.

### 1. Reduction to lines

On $V=\mathbb P^1\times\mathbb P^1$ take $D$ to be the four coordinate boundary lines together with the closure of $G=0$. In the torus the curve has equation
$$
(X-a/X)(Y-b/Y)=5B.
$$
A singular point would require $X^2=-a$ and $Y^2=-b$, whence $25B^2=16ab$, impossible for $B\ge1$. On either boundary $X=0,\infty$ the intersections are the simple roots of $Y^2=b$. Likewise on $Y=0,\infty$ they are the simple roots of $X^2=a$. Thus the curve avoids the corners and meets the boundary transversely.

The four lines cancel the canonical class, so $K_V+D$ has bidegree $(2,2)$. Put $A=\mathcal O(1,1)$ and $H=h(X)+h(Y)=(i+j)\log(\alpha)/2$. Since $X,Y$ are units, (1) implies
$$
N^{(1)}_S(D,(X,Y))\le\log\operatorname{rad}(k)+O(1)
\le\log k+O(1)\le H+O(1).
$$
Indeed, away from 5 all contacts lie above primes dividing $k$, and $k^2<F_iF_j\le\alpha^{i+j}$. Taking $\epsilon=1/2$ in (2) gives $2H\le3H/2+O(1)$ off the exceptional set, hence only finitely many such pairs there.

On the torus the exceptional set lies in the zero locus of some nonzero Laurent polynomial $\sum_{\nu=1}^N c_\nu X^{p_\nu}Y^{q_\nu}$ with distinct exponents and nonzero coefficients. A monomial has no zeros there. Otherwise at any zero the absolute values of the largest and second largest terms, in the embedding $\alpha>1$, have ratio between $1$ and $N-1$. Thus for one of finitely many pairs $\nu\ne\mu$,
$$
(p_\nu-p_\mu)i+(q_\nu-q_\mu)j
$$
is an integer in a fixed bounded interval. This places the remaining pairs on finitely many affine lines.

If infinitely many admissible pairs exist, some line contains infinitely many. Parameterizing its integer points in the unbounded direction and restricting to the fixed parities gives
$$
i=i_0+rt,\qquad j=j_0+st,\qquad 0\le r\le s,\quad s>0
$$
for infinitely many integers $t\ge0$. Indeed $i\ge1$ and $j-i\ge1$ force the indicated inequalities on the direction. We can take the initial pair to be an actual solution.

### 2. A one-variable consequence of (2)

Suppose a monic $P\in K[T]$ with $P(0)\ne0$ takes nonzero values at infinitely many $T=\alpha^t$ with even valuations outside a fixed finite set. Then $P$ is a square in $K[T]$.

To see this, write $P=U^2Q$ with $Q$ monic and squarefree. If $e=\deg Q>0$, on $\mathbb P^1$ take the reduced divisor $D'=\{0,\infty\}+\operatorname{div}_0(Q)$. The log canonical degree is $e$. Since $T$ is a unit and each positive valuation of $Q(T)$ outside the enlarged finite set is at least two, the product formula gives
$$
N^{(1)}_S(D',T)\le\tfrac12 h(Q(T))+O(1)\le\tfrac e2 h(T)+O(1).
$$
Apply (2) with $A=\mathcal O(1)$ and $\epsilon=e/4$. Outside finitely many points this gives $e h(T)\le 3e h(T)/4+O(1)$, contradicting $h(\alpha^t)=t\log(\alpha)/2$ along the infinite set. Thus $Q=1$.

### 3. Exclusion of the lines

Put $c=\alpha^{i_0}$, $d=\alpha^{j_0}$, $T=\alpha^t$.

**If $r=0$**, put $f=F_{i_0}>0$. The equation becomes
$$
T^{2s}-\frac{\sqrt5 B}{fd}T^s-\frac b{d^2}
=\frac{\sqrt5}{fd}T^s k^2.
$$
The polynomial on the left would be a square by Section 2. As a quadratic in $T^s$ it has discriminant $(5B^2+4bf^2)/(f^2d^2)\ne0$, since $\sqrt5$ is irrational. Its roots in $T^s$ are nonzero, so after substitution all roots in $T$ remain simple. This is impossible.

**If $0<r<s$**, set $u=a/c^2$, $v=b/d^2$. Equation (1) gives
$$
P(T)=(T^{2r}-u)(T^{2s}-v)-\frac{5B}{cd}T^{r+s}
=\frac{5}{cd}T^{r+s}k^2.
$$
Again Section 2 forces $P=R^2$ with $R$ monic in $K[T]$. Since $P\in\mathcal O_K[T]$ and this ring is integrally closed, $R\in\mathcal O_K[T]$. In a monic polynomial square the coefficient of the second highest nonzero term is twice the corresponding coefficient of the root, hence belongs to $2\mathcal O_K$. But $2s>r+s>2r$, so that coefficient of $P$ is $-u$, a unit. This is a contradiction.

**If $r=s>0$**, the same polynomial identity and Section 2 apply. Its constant coefficient $uv$ must be positive in the real embedding. Hence $a=b$ and $j-i=2h$ for a fixed $h\ge1$. Catalan's identity, obtained by expanding Binet's formula, now gives
$$
(k-F_{i+h})(k+F_{i+h})=-a F_h^2-B.
$$
A nonzero right side permits only finitely many integer factor pairs. A zero right side forces $k=F_{i+h}$, excluded by hypothesis. This exhausts the possible directions and proves the theorem. $\square$

**Scope.** The proposed argument addresses the fixed-index finiteness conjecture in [2]. The proof gives no explicit list of the solutions and does not require a bound on the set of indices $n$ for which a solution exists.

### Relation to the Lean statements

For [SurfaceEstimate](A245046.lean#L558), multiply the four exceptional Laurent polynomials and clear any negative exponents by a monomial. Use the largest of the four additive constants. Section 1 then gives the stated inequality with coefficient $3/4$.

[CurveEstimate](A245046.lean#L631) allows real coefficients. Suppose $U^2 Q/c$ takes the values $\alpha^{mt}k^2$ at infinitely many $\alpha^t$, with $c>0$, $k>0$ and $Q$ nonconstant and squarefree with $Q(0)\ne0$. Interpolating at sufficiently many of these distinct points shows that $U^2 Q/c$ belongs to $K[T]$. Remove any power of $T$ and divide by the leading coefficient. The resulting monic polynomial takes values of even valuation outside a fixed finite set since $\alpha$ is a unit. Section 2 would make it a square. This contradicts the odd multiplicity of each complex root of $Q$, all of which are nonzero. These two passages are part of the proposed written argument.

### References

1. OpenAI, [*Vojta’s conjecture and strong Bombieri–Lang*](https://github.com/openai/math/blob/main/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf), Theorem A, 11 December 2026. See also the [formalization scope](https://github.com/openai/math/blob/main/lean/docs/383.md) and [A. V. Sutherland's verification record](https://math.mit.edu/~drew/vojta/) for the upstream theorem. See the [audit](Audit.log) for the precise scope of the partial formalization.
2. M. Lagneau, [OEIS A245046](https://oeis.org/A245046), 16 July 2014. See also the [fixed-index problem statement](https://lefttosolve.com/p/oeis-a245046).

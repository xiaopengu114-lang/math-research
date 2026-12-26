# MO236296 · Review of the analytical reduction

**Date** 26 December 2026. **Status** AI-assisted internal review of a computer-assisted proof candidate. A separate AI instance rederived the inequalities and checked their correspondence with the two standard-library programs. This is an internal check within the same project. Human peer review, a Lean kernel proof and acceptance by LeftToSolve remain outstanding. No priority claim is made here.

**Finding.** I found no unresolved gap in the analytical reduction of the all-time first-moment bound to the stated finite checks. The conclusion depends on the correctness and successful completion of both full computations on the supplied data. The additional tests described below have a narrower scope. This review concerns the main bound only.

## 1. Source, indexing and quantifiers

I compared [Kasper’s original question](https://mathoverflow.net/questions/236296/self-adjusting-random-walk), [the platform statement](https://lefttosolve.com/p/mo-236296) and the [Lean declaration](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-236296.lean). The Git blob of the declaration examined was `043c7a14f24cbac38e972617d39578a1bea53845`.

Write $Z_0=0$, with increments of law $A$ at $Z_n\ge0$ and law $B$ at $Z_n<0$. The two laws are fixed, have means $-\alpha,\alpha$ with $\alpha>0$, and have variances at most $\sigma^2<\infty$. Fresh samples independent of the past suffice. Dependence within each contemporaneous pair is immaterial. For either half-line, the joint distribution of the present location in that half-line and its selected fresh step is the product of the restricted location measure and the relevant marginal. Mapping each product under addition and summing gives the recursive measure `walkLaw`. Hence two independent arrays can be used for a proof about these one-time laws. The source's $X_t$ corresponds to $Z_{t-1}$. At each finite time the second moment is finite by the elementary squared triangle bound.

The claimed estimate

$$
\mathbb E|Z_n|\le\alpha+0.999\,\sigma^2/\alpha
$$

implies the formal mathematical target for equal variances. To pass to a smaller variance $v_i$ on either side, independently of the original path toss a common replacement coin of probability $\delta$ at each date. The replacement for side $i$ has its original mean and variance $[\sigma^2-(1-\delta)v_i]/\delta$, achievable with two equally likely points. Every marginal of the modified chain has variance $\sigma^2$. The event of no replacement through the chosen date contributes exactly $(1-\delta)^n\mathbb E|Z_n|$ to the modified first moment. Let $\delta$ decrease to zero for each fixed $n$. This argument avoids a continuity assumption on the transition at zero.

Put $s=\sigma^2/\alpha^2$. With length unit $\alpha$ the low range $0<s\le3/2$ gives $1+0.99s$. For $s\ge3/2$, use $\alpha(1+s)$ as the unit, so $m=1/(1+s)\in(0,2/5]$. The bound $0.999$ in this unit gives $0.999(1+s)\le1+0.999s$ in the first unit. Both ranges include $s=3/2$. The case $s=0$ alternates between distances $0$ and $\alpha$.

## 2. Low range

### Record sums and stopping

For inward steps of mean 1 and second moment $q=1+s$, write $S_j$ for the sum, $M_j$ for the running maximum including zero and $D_j=M_j-S_j$. Reversal gives monotone first and second moments for $D_j$. With $J=(Y-D_j)_+$ for a fresh step, $\mathbb E J\ge1$ and

$$
0\le \mathbb E D_{j+1}^2-\mathbb E D_j^2=q-2\mathbb E D_j-\mathbb E J^2.
$$

Thus $d=\lim_j\mathbb E D_j\le s/2$. Also $M_{j+1}$ has the law of $(Y+M_j)_+$, so $d=\mathbb E G(Y^-)$ for $G(v)=\sum_{j\ge0}\mathbb E(v-M_j)_+$.

At the first passage $\zeta$ of $v>0$, optional summation at $T=\zeta\wedge k$ gives $(\mathbb E T)^2\le(2v+q)\mathbb E T$. This proves integrability of $\zeta$. Absolute summability of the stopped increments then gives $\mathbb E S_\zeta=\mathbb E\zeta=u$. No second moment of $\zeta$ is needed. For the stopped square of $v-S_j$, Fatou's lemma has the required direction because the terminal square is subtracted.

The key factorization is
$$
\sum_{j\ge0}\mathbb E[D_j\mathbf 1_{\{M_j<v\}}]=d\,u .
$$
Indeed, incorporate the negative suffix sums into the running maximum from shortest to longest. A positive increment from length $k$ requires every nonempty prefix of this suffix to have strictly negative sum. On this event $M_j=M_{j-k}$. The increment depends only on the last $k$ samples and has mean $\mathbb E D_k-\mathbb E D_{k-1}$. Sum the products using nonnegativity. With $z=q/2-d$ the resulting two upper bounds on $G(v)$ are $(v+z)u-u^2/2$ and $vu$. Splitting at $u=2z$ when $v\le z$ gives the advertised piecewise bound.

### Actual walk and last two steps

* On a positive suffix increment the walk stays on the starting side, including when it starts at zero. Conversely, the pre-sampled single-side suffix with all strict prefix inequalities forces the actual walk to use it. This licenses the occupancy factors in the drawdown sum.
* After the last strict crossing, a positive residual distance beyond the drawdown implies no intervening return to zero. Its value is the crossing excess less the subsequent running maximum on the opposite side. Dropping the pre-crossing distance increases the charge. A tie contributes zero to this residual. At the newest date the direct excess is exact when the input distance is at most 2. For larger inputs the proposed charge dominates the newest drawdown and crossing terms.
* The identities $2p_l^i-1=\epsilon_i(b_l-b_{l+1})$ for signed means $b_l$ give the claimed partial-sum majorant. With $m'=b_{t-2}$, $d_0=b_{t-2}-b_{t-1}$, its prefix at $k\ge2$ is $\epsilon_i d_0+\min(k-1,Q-\epsilon_i m')$. The negative part of $\epsilon_i d_0$ is absorbed at the second index because $Q-\epsilon_i m'\ge-\epsilon_i d_0$. Padding missing centered terms by zero covers $t=1$. Summation against the decreasing history is therefore valid.
* For $2v\le j+B$, the difference $v(1-x/(j+B))^2-(v-x)$ on $0\le x\le v$ is nonnegative. Outside that interval the proposed bound on $(v-x_+)_+$ follows directly. The high branch of $L_j$ uses the second moment of $v-S_j$. The two branches have common derivative $B/(j+B)$ at the join.
* The chord on $[0,2]$ for $\mathbb E|x-Y_i|$ keeps the two endpoint contributions. The coefficient of the side-specific lower bound $L(i,y)$ is nonpositive. For $c_0<0$, the unrounded positive branch of the lower envelope is increasing and concave in $|y-1|$, with zero at $B/8$. Splitting at both corresponding nodes permits interpolation after rounding down. For $c_0\ge0$, the combined cost for $y\le2$ is $c_0|y-Y_i|+(1-c_0)(|y-Y_i|-2)_+$, a convex function. At zero the two special corrections use $(T-R)(2R-T)\le T^2/8$ and $2R(T-R)\le T^2/2$. Beyond 2 the excess charge is constant and the square-root bound is convex up to the chosen last node, where the upper value 2 is valid. All these estimates still apply if the convention at zero is reflected together with the labels.

### Finite reduction

The nodal allocation preserves mass, signed mean and total first moment using the two extra moment coordinates. For fixed laws the objective is affine on every cut cell. On a fixed positive support, the active rows are mass, possibly height, possibly a boundary for $d_0$, and possibly a cut for $m'$. If these rows fail to have full column rank the point lies in a feasible short segment. This gives a second way to enumerate the required vertices, implemented in the diagnostic below.

At each vertex the boxes for $d_i/s$ cover $[0,1/2]^2$. Each sign of $\beta_i$ uses the correct endpoint for its linear contribution. The remaining factor $1-\beta_i$ is nonnegative and $g$ is increasing in its second argument. Outward steps use the same side's $z$, inward overshoots the opposite side's $z$. The shift costs use $\mathbb E(Z-\theta)^2=s+\theta^2$ for $Z=Y_i-1$. Only the zero shift is admitted when the lower edge $A=0$. The shift search needs a feasible witness, so early termination or a suboptimal direction cannot invalidate a passed inequality.

For the transformed difference at $u=1/|Z|$, the separate lower bounds on the second derivative are $-5,-5,-27,-6,-3/4$. The term $-27$ uses $K\le6$ and $(uL_j(1/u-1))'\ge-(j+1)$. Kinks have nonnegative derivative jumps. The budget check implies $C_i\le1.49$, since the sum of the two negative contributions is bounded below by $-1/2$. Adding $24u^2$ makes the difference convex, so the required additional grid margin is $24/(4N^2)=6/N^2$. The opposite signs in $(1\pm\theta u)^2$ agree with $Z<0$ and $Z>0$ in that order. The program rounds nonnegative weighted terms up, handles the signed linear part before the final ceiling, and takes the ratio using the exact positive denominator.

The induction only uses $H_l\le1+s$ at earlier dates. The initial bound $H_1\le\sqrt{1+s}$ and the certified $H_{t+1}\le1+0.99s$ propagate it.

## 3. High range

### Tail estimate

With the second length unit, both $\mathbb E Y_i$ and $\mathbb E Y_i^2$ equal $m$. Hence $\mu_i(dy)=y^2\mathcal L(Y_i)(dy)/m$ has mass one. For $\omega=1/y$, its first reciprocal moment is 1 and its second is $\mathbb P(Y_i\ne0)/m$. This last factor handles atoms at zero.

For the quartic continued by its tangent, the derivative has Lipschitz constant 3. In the tail lemma the region $u\ge3/5$ works because $\frac32(1+u+u^2+u^3)/u^3$ is decreasing and is below 16 at $3/5$. On $[1/4,3/5]$ the derivative bound $1+3u-48u^2+58u^3$ is negative. On $[0,1/4]$ the unrestricted maximum over $x\ge0$ of $a x+3x^2/2-3x^3/4$ is $4((1+a)^{3/2}+1+3a/2)/9$. Convex interpolation of this maximum for $a=D^3/v^2<v$ gives the second branch of $T(D,v)$.

The linear Taylor term on one step is $-mu^3$. After adding the remainder bound the term without the integral is $-m(1-3/(2D))u^4$, matching the tangent in the scale $D$. For $D_j\ge16$, the inequality $6D\le7D_j-10.5$ follows from $D-D_j\le8/15$ and gives the integral comparison used for the increasing sequence of scales. I also recomputed the two integrals of $T$ and $T/D$ by splitting at $D=v$. Their constant limit yields $9/32$ plus the displayed terms involving $L_0$. Here $\bar m$ is a rounded upper bound used in the tail term. It can slightly exceed the actual band endpoint.

### Conditional inequalities and induction

Expanding the step residual against the original law gives

$$
\mathbb E u(x-Y)-u(x)
+m\{(u(x)-v(x))/\tau-h-b(\lambda-\ell)-\textstyle\int R\,d\mu\}
+c(m/m_0-1).
$$

The $p$ terms cancel. When $m_0>0$ the last term is nonnegative. The expansion requires assigning the value $-c$ to the product at $Y=0$. When $m_0=0$ both $c$ and the derivative correction $d$ vanish and the last term is omitted. The auxiliary functions used here are measurable by piecewise interpolation.

All basis functions in one band share the same layer probabilities $m/\tau_j\le1$. At a charged step, the current auxiliary state and the event that the step is reached only involve earlier auxiliary coins. They are independent of the walk. Averaging the next coin gives precisely the convex combination of adjacent layers. The residual upon reaching layer $K$ is evaluated strictly before time $n$ because $K\ge1$. If the walk runs out of history first, the auxiliary function is evaluated at zero. The state terms are combined before bounding them by a nonnegative affine majorant.

Only the summation by parts for the occupancy term can use the terminal signed mean. It is bounded by $M=\max(1,H_n)$, so the centered part is at most $M/2$ times the total variation with both ends padded by zero. Repetition leaves it unchanged and truncation cannot increase it. The level-set formula for the optimal cost follows in both directions by integrating indicators and then using the positive-part and absolute-value inequalities on the integrated minimizers. Minimizing on each fixed step size gives a pointwise bound by a continuous function of the prices. No measurable choice of the optimizing vector is needed. Thus $H_n\le0.999 M$ excludes $H_n>1$ and closes induction without assuming the bound at the terminal date.

For the mixture on a triangle the missing term in the vertex average is the sum over edges of $\theta_p\theta_q(b^p-b^q)(q-p)$ coordinatewise. The slopes of the integral intercepts give the same sign. The correction is included before maximizing. In the singular stationary case a null direction preserves the quadratic value until the boundary. Otherwise the program tests the unique interior stationary candidate and the edge maxima.

### Continuum coverage

* Along $x$, every piece is quadratic after inserting the translated knots. The coefficient of $t(1-t)$ on a cell of width $h$ is minus half the physical second derivative times $h^2$. The formula for the interior excess over the larger endpoint is $(C-|a-b|)^2/(4C)$ when $C>|a-b|$. Outside the last location node the two functions have slope 1 and the translated difference cannot increase. Bernstein subdivision of the terminal quartic is sufficient since the basis functions are nonnegative. The last ray of the terminal difference has nonnegative slope.
* With $\omega=1/y$ on an ordinary interval the derivative is continuous across translated knots. Taylor expansion from $x-y$ to $x$ bounds the second derivative below by $-(L^++L^-)y^2-2c$. The reciprocal interval width $\Delta$ satisfies $\Delta\max|y|\le1/N$. The error after multiplying by $y^2$ is at most $(L^++L^-)y^2/(8N^2)+C_j/(4N^2)$. At infinity the signed quadratic coefficient is at least $-32-64-32-4=-132$, so $-144$ is safe.
* On the band starting at zero, a segment of length $2^{-10}$ meets at most one primary knot. The integral of the piecewise constant curvature against the triangular weight is monotone in that short length. The limits on both sides of each knot are covered, with a separate opposite-side curvature at $x=0,y>0$. At a final ray start the outward limit for the constant-slope continuation is also the first node value in that direction. On the other bands, apply the second-derivative bound to $y^2(D-R)$ itself, with the endpoint at zero equal to $-c$. The constant error divided by $m_0$ is valid since $m\ge m_0>0$.
* For the reciprocal tail function, differentiating the supplied expression for $C(z)$ gives the stated bounds. In units of $z^{-3/2}$ the potentially negative contributions to the second derivative of $\Theta(1/z)$ have magnitude at most $(6-1-7/32)/16+9/64+63/128<2$ for $0<z\le1/16$. Thus $1/(16N^2)$ suffices on the ordinary cells above 16. The far estimate uses $z\log(1/(16z))\le7/8192$, valid by monotonicity there. The positive series tail estimate for the logarithm and the upper square root multiply nonnegative factors.
* The dual quadratic has $c_*\ge0$. The chord of $(1-1/(4N^2))\omega^2$ is bounded by $\omega^2$ on ordinary intervals. At the segment reaching $\omega=0$ its excess is at most $1/(4\cdot8192^2)$. The test $2048c_*\ge |p_*|$ ensures outward monotonicity on both small-step rays. The two reciprocal moment bounds remove the dual correction after integration. The same reasoning applies to the two signs of $w$ in bounding the parameter domain.
* I checked the integer scale conversions for the translated quadratic, signs at the reflected knots, the scaled occupancy recursion, affine majorants, the integral intercept and the edge correction. The computed lower band edges are rounded down and the minimum waiting times bound the right edges from above. Consequently the checks cover all $m\in(0,2/5]$, even for arbitrarily small positive $m$.

## 4. Additional diagnostics and remaining dependencies

Run the diagnostic from the directory containing this review, passing the path to the actual certificate directory.

```text
python -B crosscheck.py path/to/certificate
```

The diagnostic imports both verifiers to compare their outputs. It uses Python 3.10 or later and the standard library, with assertions enabled. The independent comparisons passed as follows.

| Check | Scope |
|---|---:|
| Low profiles from an alternative active-row enumeration with exact Gauss–Jordan elimination | 20,040 profiles across both nodal families and all seven bands |
| Direct transformed scalar expressions compared with rounded program values | 14,448 selected entries |
| Occupancy costs compared with direct enumeration of small piecewise-linear objectives | 360 instances |
| Exact area equality and separating-axis tests on triangles within each parameter band | 986 triangles and 100,962 pairs |
| Residual maxima reconstructed by direct rational function values at endpoints and midpoints | 375 selected step nodes spanning 121,697 position pieces |

The extra triangle check uses containment, positive orientation, disjoint interiors and equality of total area. A finite union of closed triangles with these properties covers the closed target triangle. The selected scalar comparisons use a finer lower square root to check consistency with the published upper calculations. For the residual tests, all selected maxima agree exactly after rounding upwards. Selection includes the smallest magnitudes of both signs, infinity, all five parameter bands and the first and last layers in each band.

The diagnostic reuses the supplied mesh definitions, data loading and scale constants. It does not independently reproduce every program decision. For a full check rerun both `verify_low_exact.py` and `verify_rational.py`. The second program requires the five original pairs of coefficient and triangulation files. The two verifier scripts were reviewed at the following SHA-256 values.

```text
97d90d3ff20175d94eb83354a28115f2c51b78bab060baf9c2d88a698d4098df  verify_low_exact.py
a723ab4329adb5e45274395ce013893870996be99736370266670faf03a4b546  verify_rational.py
```

The remaining trust assumptions include the analytical arguments, the standard-library verifier implementations, Python integer and rational arithmetic and the execution environment. The search that produced witness coefficients and the optional accelerated checker need no correctness assumption for the standard verification route. A reader examining an edited manuscript should compare its definitions and constants with the audited version.

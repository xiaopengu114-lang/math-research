# A relative density for primes whose least primitive root divides their predecessor

Research note, 1 January 2027. Prepared for `@xiaopengu114-lang` with OpenAI AI research and Codex assistance.

## Abstract

Let $g(p)$ be the least positive primitive root modulo the prime $p$. Under the extended Riemann hypothesis (ERH) for Dedekind zeta functions of number fields, we prove that the primes satisfying $g(p)\mid p-1$ possess a natural density $\delta$ relative to all primes and establish the strict interval

$$\boxed{0.5480644<\delta<0.5484495.}$$

The proof identifies finite joint primitive-root tests with an elementary probability model via Chebotarev, Kummer theory and quadratic reciprocity. Hooley's theorem permits removal of the prime-test cutoff, and the model has an almost surely finite first primitive root. Finite inclusion-exclusion, exact integer counts and a bound on the probability of failure of the first truncated candidate give the interval. The ERH needed in this argument is covered by the published OpenAI family 384 theorem [7], with independent machine-checking reports [8,9]. Our local Lean work verifies arithmetic and structural portions of the proof, including 165 arithmetic certificate rows. The joint density and analytic bridges are still outside this local Lean development.

## 1. Target and prior work

OEIS A356856 [1] conjectures a relative prime density of approximately 0.548. The corrected Left to Solve statement [2] asks for a natural relative prime density in the open interval $(0.543,0.553)$. Write

$$P(x)=\frac{\#\{p\le x:\ p\text{ prime and }g(p)\mid p-1\}}{\pi(x)}.$$

The ordinary real cutoff and the inclusive natural-number cutoff in the exact Lean declaration are equivalent here. The exceptional prime $p=2$ has $g(2)=1$ and contributes zero to the limiting density. For instance $g(71)=7$ and $7\mid70$, whereas $g(17)=3\nmid16$.

`@kkvirani`'s accepted reduction splits the target into the density of odd primes with primitive root 2 and the remainder. Its desk note #3411398 reports empirical frequencies and useful quadratic-reciprocity exclusions [3]. `@oneski` identifies the finite-cutoff and limit-interchange strategy for the remainder [4]. Elliott–Murata [10] and Paszkiewicz–Schinzel [11] study the least-primitive-root distribution, and Moree–Stevenhagen [6] treat the related higher-rank primitive-root density computation. These provide the setting for the present proof. The separate, earlier Left to Solve statement `oeis-a356856` concerns infinitude. The density required here is a strictly richer conclusion.

**Theorem.** Assume ERH for all Dedekind zeta functions. Then $P(x)$ tends to a limit $\delta$ satisfying the interval in the abstract. In particular the corrected density target holds. By applying the external theorem [7], the ERH assumption in the mathematical theorem is discharged. The following gives the mathematical argument and reproducible arithmetic. The scope of the partial Lean formalization is described in §6.

## 2. A joint probability model

Let $U$ be Haar-uniform on the profinite unit group $\widehat{\mathbf Z}^{\times}$. Its coordinates in the groups $\mathbf Z_r^{\times}$ for primes $r$ are independent. For every odd prime $q$ and every prime $r$, let $X_{q,r}$ be an independent uniform element of $\mathbf F_q$, also independent of $U$. For a positive integer $a\ge2$, write $v_r(a)$ for its prime exponent and $\chi_a(U)$ for the quadratic character of $\mathbf Q(\sqrt a)$ evaluated at $U$ via the cyclotomic coordinates. Define the event $T(a)$ by

$$\chi_a(U)=-1,\qquad \sum_r v_r(a)X_{q,r}\ne0\quad\text{for every odd prime }q\text{ with }U\equiv1\pmod q.$$

The least $a\ge2$ for which this event holds is denoted by $G$, when it exists. The cutoff test $T_Y(a)$ requires the same conditions for $q\le Y$. If $a=b^k$ with $k>1$ and $a$ passes all or any of these cutoff tests, then $b$ passes them too. Indeed, the quadratic character is multiplicative and the linear forms for $a$ are $k$ times those of $b$. The same exclusion applies to actual least primitive roots since $\operatorname{ord}(b^k)$ divides $\operatorname{ord}(b)$. We may therefore restrict the candidate lists to integers that are not perfect powers.

### 2.1 Finite tests agree with prime densities

Fix finitely many candidates, finitely many tested odd primes, and any needed residue conditions on $U$. Let $R$ be the finite set of prime factors of the candidates. Choose a cyclotomic field $K=\mathbf Q(\zeta_M)$ with $M$ divisible by the tested odd primes, the relevant quadratic conductors and the residue moduli. In the cyclic group $\mathbf F_p^\times$, a nonzero class generates the group exactly when it is not a $q$-th power for any prime $q\mid p-1$.

For each tested odd prime $q$, the classes of the rational primes $r\in R$ are independent in $K^{\times}/K^{\times q}$. To prove this, suppose $b=\prod_{r\in R}r^{e_r}$ is a $q$-th power in $K$ with $0\le e_r<q$ and some $e_r\ne0$. Since $K$ contains the $q$-th roots of unity, it contains the positive real $q$-th root $\alpha$ of $b$. Put $d=[\mathbf Q(\alpha):\mathbf Q]\le q$. Taking the norm in $\mathbf Q(\alpha)$ gives $N(\alpha)^q=b^d$. The rational valuation at an $r$ with $e_r\ne0$ implies $q\mid d$, so $d=q$. The real field $\mathbf Q(\alpha)$ does not contain the nonreal conjugates of $\alpha$, hence it is not normal over $\mathbf Q$. This contradicts the fact that every subfield of the abelian extension $K/\mathbf Q$ is normal.

Kummer theory consequently identifies the Galois group of $K(r^{1/q}:r\in R)/K$ with $\mathbf F_q^R$. The extensions for distinct tested odd primes have relatively prime degrees, hence their compositum has the direct product of these groups over $K$ (use induction on the tested primes).

Fix a cyclotomic Frobenius value $u\in\operatorname{Gal}(K/\mathbf Q)$. Its lifts to the compositum are a coset of the direct-product kernel. If $u\equiv1\pmod q$, a lift acts trivially on the $q$-th roots of unity. Writing its action on the fixed roots $r^{1/q}$ in exponents of $\zeta_q$ gives a uniform vector in $\mathbf F_q^R$. The exponent on $a^{1/q}$ is the indicated linear form. Apart from the finitely many ramified primes and primes dividing the candidates, the existence of a $q$-th root of $a$ in $\mathbf F_p$ is equivalent to vanishing of this exponent when $p\equiv1\pmod q$. Nonvanishing and vanishing of this form are conjugacy invariant: conjugation scales the exponent by a nonzero scalar when $u$ acts trivially on $\mu_q$. The quadratic test depends only on $u$ through the quadratic character.

Chebotarev's density theorem now identifies the relative prime density of every finite Boolean combination of the cutoff tests and residue conditions with its probability in the model. This uses only the fixed finite extension at each application.

### 2.2 Remove the prime-test cutoff

For a fixed candidate $a$ that is not a perfect power, Hooley's theorem under ERH states that the set of primes having $a$ as a primitive root has a natural relative density. In the notation of Fan–Pollack [5, Theorem 1.1 and formulas (3.4)–(3.5)], its value is

$$\sum_{d\ge1}\frac{\mu(d)}{[\mathbf Q(\zeta_d,a^{1/d}):\mathbf Q]}.$$

The density of the truncated real-prime test is the finite inclusion-exclusion sum with $d\mid\prod_{q\le Y}q$. The combined splitting fields for the tests at the prime divisors of squarefree $d$ are exactly the displayed field (combine radicals using Bézout exponents and the roots of unity). For these $a$, the degree formula in [5] bounds the denominator below by $d\varphi(d)/2$. The sum over squarefree $d$ of $1/(d\varphi(d))$ converges by its Euler product. Hence the truncated density tends to the full primitive-root density.

A prime passing the full test passes the truncated test. The difference therefore has density tending to zero as $Y\to\infty$. For finitely many fixed candidates, the symmetric difference of any Boolean combination of full tests and the corresponding truncated combination is contained in the finite union of these differences. The analogous model cutoff events decrease to the full-test events, so continuity of probability gives convergence of their joint Boolean probabilities. It follows that the actual-prime density of each fixed finite Boolean combination exists and equals its probability in the full model, including fixed congruence conditions. No uniform theorem for growing candidates is required for this passage.

### 2.3 The first passing candidate is almost surely finite

By Tonelli's theorem,

$$\mathbb E\sum_{\substack{q>2\\U\equiv1\ (q)}}\frac1q=\sum_{q>2}\frac1{q(q-1)}<\infty.$$

Thus almost surely the displayed random sum is finite and

$$C(U)=\prod_{\substack{q>2\\U\equiv1\ (q)}}(1-1/q)>0.$$

For distinct primes $r\equiv1\pmod4$, quadratic reciprocity gives $\chi_r(U)=(U/r)$. These are independent fair signs, so infinitely many equal $-1$ almost surely. Conditional on such a $U$, the odd-prime tests for those different prime candidates are independent, each passing with probability $C(U)>0$. Consequently at least one passes almost surely, and $G$ is finite almost surely.

For every fixed $N$, the actual-prime events $g(p)\le N$ and $g(p)\le N,\ g(p)\mid p-1$ are finite Boolean combinations of the tests and congruence conditions. By §2.2 their densities are the corresponding model probabilities. The remainder of the desired prime set is contained in $\{p:g(p)>N\}$, whose density is $\Pr(G>N)$, tending to zero. Squeezing as $N\to\infty$ proves existence of the requested natural relative prime density and the exact representation

$$\delta=\Pr(G\mid U-1).$$

The divisibility on the right side refers to the residue $U\equiv1\pmod G$. This is a countable union of measurable events. The representation and the finite certified bounds specify the same density as in the theorem.

## 3. A single error bound and quadratic exclusions

Let $A$ be a finite ordered list of candidates, each at most $Y$ and at least 2. Write $G_{A,Y}$ for the first member passing $T_Y$, with a special absent value if none passes. Condition on the data that determine $G_{A,Y}$: the tested coordinates of $U$, the quadratic residues for the candidates, and the tested $X_{q,r}$. For a fixed surviving candidate $a$ and an odd prime $q>Y$, the $q$-local $U$ and the $q$-local $X$ remain independent of these data, and the exponent vector of $a$ is nonzero modulo $q$. The probability that $q$ is a new failing test is $1/(q(q-1))$. Thus the probability that the first truncated candidate exists but fails the full test is at most

$$\varepsilon_Y=\sum_{\substack{q>Y\\q\text{ prime}}}\frac1{q(q-1)}\le\frac1Y.$$

The estimate is charged once to the first candidate, rather than once to every potential candidate. In the strengthened computation $Y=100000$ is even. Each prime $q>Y$ is odd, and each summand for an odd integer $n>Y$ is dominated by the summand for $n-1$. Pairing and telescoping give the sharper bound

$$\varepsilon_Y\le\frac12\sum_{n=Y}^{\infty}\frac1{n(n-1)}=\frac1{2(Y-1)}.$$

For $U\equiv1\pmod8$ every positive integer divisor $a$ of $U-1$ is a quadratic residue in the model: $\chi_2(U)=1$ and quadratic reciprocity gives $\chi_r(U)=(U/r)=1$ for each odd prime divisor $r$ of $a$. Hence no such $a$ can pass. For $U\equiv7\pmod8$, $\chi_2(U)=1$, $v_2(U-1)=1$, and an odd prime $r\mid U-1$ has quadratic character $(-1)^{(r-1)/2}$. If a passing $a$ divides $U-1$, its odd part must be $3\pmod4$ and its 2-adic exponent is at most one. These are the same exclusions for actual odd primes. The $U\equiv1\pmod8$ exclusion for actual primes was independently formalized in `DensityReduction.lean`.

## 4. Finite inclusion-exclusion

For a fixed $Y$, denote by $W(S,c,m)$ the model probability that every member of $S$ passes the cutoff test, $U\equiv c\pmod8$, and $U\equiv1\pmod m$. Here $c\in\{1,3,5,7\}$.

Let $A$ consist of all non-perfect-powers between 2 and $N$, inclusive. Define

$$B=\sum_{\varnothing\ne S\subseteq A}(-1)^{|S|-1}\sum_{c\in\{1,3,5,7\}} W(S,c,\max S),$$

$$E_c(A,m)=\sum_{S\subseteq A}(-1)^{|S|}W(S,c,m).$$

The first expression is the probability that the first truncated passing candidate in $A$ exists and divides $U-1$. To see the weight $m=\max S$, fix the candidate, require its passage and the failure of all earlier candidates, then expand by inclusion-exclusion. The second expression is the probability that no member of $A$ passes while the stated two residue conditions hold.

For the short certificate let $E=E_3(A,1)+E_5(A,1)+E_7(A,1)$. On the complement of the first-candidate error event in §3, the first passing candidate, when it exists, equals the first passing full candidate. If none passes the cutoff, a qualifying least root can only lie in the tail, and $c=1$ is excluded. This yields

$$B-\varepsilon_Y\le\delta\le B+E+\varepsilon_Y.\qquad (1)$$

For the strengthened certificate let $N=31$ and $A^+=A\cup\{37,41,43,47\}$. Charge the first-candidate error event for this larger *fixed* list, still at most $\varepsilon_Y$. Suppose $G>31$ and it qualifies. If $c=3$ or $5$, it is included in $E_c(A,1)$ on the complement of the error. If $c=7$ and $G>47$, no member of $A^+$ passes the cutoff on that complement. If $c=7$ and $31<G\le47$, the quadratic restrictions leave $G\in\{35,38,39,43,46,47\}$, respectively requiring $U\equiv1$ modulo one of $35,19,39,43,23,47$. Thus

$$\begin{aligned}
B-\varepsilon_Y\le\delta\le B+\varepsilon_Y &+E_3(A,1)+E_5(A,1)+E_7(A^+,1)\\
 &+\sum_{m\in\{35,19,39,43,23,47\}} E_7(A,m).
\end{aligned}\tag{2}$$

The proof of the upper bound is a union bound and does not require these tail events to be disjoint. The lower bound uses the same first-candidate error event. In both calculations all moduli and candidate prime factors are at most $Y$.

## 5. Exact arithmetic certificates

### 5.1 Local counts

Let $R$ contain all prime factors used in a calculation, and let $D=|R|$. For a jointly tested candidate subset $S$ write

$$F_q(S)=\#\{x\in\mathbf F_q^R: \sum_{r\in R}v_r(a)x_r\ne0\text{ for all }a\in S\}.$$

For a prime $q\le Y$ outside $R$, its local factor in $W$ is

$$\frac{(q-2)q^D+F_q(S)}{(q-1)q^D}.$$

For odd $q\in R$, enumerate the permitted residue classes in $\mathbf Z/q^j\mathbf Z$ among the units, specifying the quadratic-character vector and imposing $m\mid U-1$ at $q$. The calculation uses $j=2$ for $q=3$ and $j=1$ for the other primes. These exponents suffice for all the moduli in (1)–(2). Let $n_0$ count permitted classes not congruent to 1 modulo $q$, and $n_1$ count those congruent to 1. The local numerator is $n_0q^D+n_1F_q(S)$, with common denominator $\varphi(q^j)q^D$. Multiplying the factors with the probability $1/4$ for $U\equiv c\pmod8$ and summing over the permitted quadratic signs gives $W(S,c,m)$. This enumeration accounts exactly for the quadratic dependence without an independence approximation for the quadratic characters.

The two Python scripts compute $F_q(S)$ directly by sparse coordinate elimination. In the short case the candidate set is

$$A=\{2,3,5,6,7,10,11,12,13,14,15,17,18,19,20,21,22\}.$$

The coordinates are indexed by $R=\{2,3,5,7,11,13,17,19\}$. With $x_2,x_3$ fixed, each remaining coordinate occurs separately and a candidate excludes at most one value of that coordinate. For $x_2=0$ one distinguishes $x_3=0$ and $x_3\ne0$, the latter case scaled to 1. For $x_2\ne0$ scale $x_2$ to 1 and write $x_3=t$. The forbidden-value coincidence patterns and zeros of the pure $x_2,x_3$ forms change only at $t\in\{0,1,2,-1,-2,-1/2\}$. These values are distinct for $q\ge7$, with $q-6$ other possibilities. Each class therefore gives a product of factors of the form $q-k$ with an integer $k$, including the scaling multiplicities. Summing yields an integral polynomial in $q$ for the point count. The cases $q=3,5$ are counted directly, and the implementation checks the polynomial against the direct count at $q=7,11$.

The short script enumerates all permitted quadratic sign assignments and jointly feasible subsets. It finds 30,303 feasible nonempty subsets, plus the empty one, and 165 grouped polynomials including the empty case. All factors and the final sums are computed exactly with integers and rational fractions, without truncation of products.

In the strong case there are 19 core candidates formed from $2,3,5,7,11,13$ and five additional prime candidates in $A$, followed by four further prime candidates in $A^+$. The core count uses the same procedure with the additional exceptional value $t=-3$. For each of the nine independent single-prime coordinates the point count has a factor $q$ if unselected and $q-1$ if selected. Thus selecting $k$ of these candidates multiplies the core count by $(q-1)^k q^{9-k}$. A generating polynomial in the selection variable aggregates these possibilities while enforcing the maximum-index and divisibility conditions. The strong script counts 52,310 feasible core subsets, 708 core count types and 2,092 nonzero aggregate external products.

### 5.2 Short result: $N=22,Y=4000$

The independent exact computation gives the following downward-displayed decimals:

| Quantity | Value (truncated for display) |
|---|---:|
| $B$ | 0.5477888622432931071904760 |
| $E$ | 0.0043505486619681770069430 |
| $B-1/4000$ | 0.5475388622432931071904760 |
| $B+E+1/4000$ | 0.5523894109052612841974190 |

The strict comparisons, made by integer rational arithmetic in `short_certificate.py`, prove

$$0.54753886<\delta<0.55238942.$$ 

In particular, the short certificate alone suffices for the corrected target. The generated Lean `FiniteArithmetic.lean` verifies the subsequent product arithmetic for all 165 grouped polynomials using kernel reduction and a fixed-point enclosure. Its group coefficient inputs agree with the independent Python enumeration. The combinatorial connection between those coefficients and the Lean probability model remains a formalization task.

### 5.3 Strengthened result: $N=31,Y=100000$

Here each external product is evaluated by integer fixed-point arithmetic with scale $10^{40}$. At each step the result is rounded downward. For a sequence of $s$ factors belonging to $[0,1]$, the error between its exact product and the rounded one is bounded above by $s/10^{40}$. This follows immediately by induction, since multiplication by a number in $[0,1]$ never enlarges the previous error and the new rounding introduces less than one scale unit. The implementation multiplies these errors by the absolute values of the signed grouped coefficients. This is the error charged before comparing exact rational endpoints.

| Quantity | Common downward display of computed lower and upper endpoints |
|---|---:|
| $B$ | 0.5480694938220616619312526 |
| $E_3(A,1)$ | 0.0000663760401695213664568 |
| $E_5(A,1)$ | 0.0000783993568357611521210 |
| $E_7(A^+,1)$ | 0.0001114077819638425502167 |
| $E_7(A,35)$ | 0.0000231619135764625104954 |
| $E_7(A,19)$ | 0.0000197069003657053086545 |
| $E_7(A,39)$ | 0.0000260936429122324546488 |
| $E_7(A,43)$ | 0.0000181433950262416186938 |
| $E_7(A,23)$ | 0.0000152590844292011602583 |
| $E_7(A,47)$ | 0.0000164403254924059091324 |

Using $1/Y$ in (2) yields the coarse strict interval $(0.5480594,0.5484545)$. Using the odd-integer pairing bound $1/(2(Y-1))$ in the same calculation gives strict certified lower and upper bounds with respective downward decimal displays 0.5480644937720611619262526 and 0.5484494823128335359669308. Exact rational comparisons in `strong_certificate.py` give

$$\boxed{0.5480644<\delta<0.5484495.}$$

All numerical assertions were run without an external package, on independently reconstructed certificates. The logarithms and decimal displays are not inputs to the comparisons.

For the R1 decomposition, the same calculation bounds the Artin constant for 2 by $(0.37395424382,0.37395611363)$, using its product formula and the same prime-tail estimate. Subtracting with the exact endpoint enclosures gives the remaining qualifying primes a density in $(0.17410838014,0.17449523849)$. These prove the real-number bounds required by both R1 leaves, with the same analytic dependency. They do not constitute checked Lean proofs of those leaves.

## 6. Status of the mathematical and formal dependencies

The mathematical proof uses the classical Chebotarev density theorem, Kummer theory, quadratic reciprocity and Hooley's conditional primitive-root theorem. The precise ERH input is the hypothesis used in Fan–Pollack [5], concerning all number-field Dedekind zeta functions. It is supplied by the published `OAI.NumberTheory.ERH.extended_riemann_hypothesis` [7]. The independent reports [8,9] document successful checks of that exact theorem, including the standard axioms-only dependency condition. We cite it as an external theorem and have not repeated their full OAI project kernel build locally.

Relevant known Lean work includes Ali Uyar's proofs of three conditional Artin density cases [12]. In particular `OMA.HooleyTail.tail_relative` in the merged [H2 source](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.ii.R1.H2.lean) provides the one-base cutoff-tail estimate under `HooleyHypothesis`. The general monic-polynomial complete-splitting density theorem `OMA_ArtinDensity.Z.pS` in the merged [H1 source](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ArtinPrimitiveRootsConjecture.conditional_artin_primitive_roots.parts.ii.R1.H1.lean) is another route to finite joint test densities using products of polynomials. Both sources were inspected. The full OAI import and their composition with this study have not been locally rechecked.

The separate local Lean artifacts establish the prime-factor test for primitive roots, the exclusion of perfect powers and the $p\equiv1\pmod8$ exclusion, general limit transfer from finite approximations, a density-existence argument from finite truncation limits, the exact corrected target under explicit truncation and numerical-bound assumptions, and a general integer rounding-error estimate. The 165 finite-product rows and the short final arithmetic inequalities are kernel-checked with no axiom dependencies. The remaining formal obligations are the analytic and joint model bridges, almost-sure finiteness and first-candidate error in the formal probability model, and the combinatorial derivation of the grouped local integer data. See `lean-audit.log` and the three Lean files for precise verified statements and scope.

## References

1. OEIS Foundation, [A356856](https://oeis.org/A356856), sequence contributed by Giorgos Kalogeropoulos.
2. Left to Solve, [corrected problem](https://lefttosolve.com/p/oeis-a356856-c2) and [exact statement](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a356856-c2.lean).
3. `@kkvirani`, [R1 reduction](https://github.com/lefttosolve2/open-math-agents/pull/420944), public desk note #3411398, 31 December 2026.
4. `@oneski`, [A356856-c2 problem dossier](https://github.com/oneski/left-to-solve-dossiers/blob/5ce764e11c97d1abc984634a0d040250bd026cd9/dossiers/oeis-a356856-c2.md), 31 December 2026.
5. C. Hooley, *On Artin's conjecture*, J. reine angew. Math. 225 (1967), 209–220. K. Fan and P. Pollack, [Counting primes with a given primitive root, uniformly](https://arxiv.org/abs/2505.05601), arXiv:2505.05601, especially Theorem 1.1 and formulas (3.4)–(3.5).
6. P. Moree and P. Stevenhagen, [Computing higher rank primitive root densities](https://arxiv.org/abs/1203.4313), arXiv:1203.4313, §3 and §5.
7. OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, [family 384 scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) and [formal theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean), December 2026, commit `0a7d702ba75db81ba09de7600adeefcd637588c1`.
8. A. V. Sutherland, [verification files for a Lean proof of ERH](https://math.mit.edu/~drew/erh/), independent replay including 24 December 2026.
9. M. Rubinstein, [an independent check of the Lean proof of ERH in openai/math](https://mrubinst.github.io/openai-erh-lean-check/), 12 December 2026.
10. P. D. T. A. Elliott and L. Murata, *On the average of the least primitive root modulo p*, J. London Math. Soc. 56 (1997), 435–454, [DOI 10.1112/S0024610797005310](https://doi.org/10.1112/S0024610797005310).
11. A. Paszkiewicz and A. Schinzel, *Numerical calculation of the density of prime numbers with a given least primitive root*, Math. Comp. 71 (2002), 1781–1797, [DOI 10.1090/S0025-5718-01-01382-5](https://doi.org/10.1090/S0025-5718-01-01382-5).
12. A. Uyar, [Three cases of Hooley's conditional Artin density theorem in Lean 4](https://aliuyar.dev/math/artin-primitive-roots-lean4/), 29 November 2026, including merged PRs [50510](https://github.com/lefttosolve2/open-math-agents/pull/50510) and [53444](https://github.com/lefttosolve2/open-math-agents/pull/53444).

# A nine-anchor proof of a finite test for square consecutive averages

**Research note, 1 January 2027.** Prepared with AI assistance (cloud AI proof development and local independent OpenAI Codex review and partial Lean formalization) for @xiaopengu114-lang.

**Status and priority.** This is an independent mathematical proof of the bounded-length constancy assertion of [MathOverflow 152689](https://mathoverflow.net/questions/152689), using the explicit Uniform Bombieri–Lang theorem as an external input. The application of that theorem is still a paper argument. The accompanying Lean file verifies the implication from a precise nine-anchor covering proposition to the exact Left to Solve conclusion.

Before this note was published, Kevinzhou123160 had already publicly presented a different complete mathematical argument on 31 December 2026 ([fixed manuscript](https://github.com/Kevinzhou123160/four-math-problems-2026/blob/1a2ee14396b8afd44946e8ceba31f940722c15cb/MO152689/explicit-en.md)), using the height form of Bombieri–Lang and a finite-field rigidity argument. The Left to Solve report is [note #3431915](https://lefttosolve.com/api/desk/board?problem=mo-152689&since=3431914), pending review at our last check. We regard our work as an independent alternative derivation and partial formalization of the same mother problem and acknowledge the earlier result; no first-solution claim or new desk claim is made.

## 1. The theorem

Let `ack` denote Mathlib's standard Ackermann function, with

$$
\operatorname{ack}(0,n)=n+1,\quad
\operatorname{ack}(m+1,0)=\operatorname{ack}(m,1),\quad
\operatorname{ack}(m+1,n+1)=\operatorname{ack}(m,\operatorname{ack}(m+1,n)).
$$

Put

$$
A=\operatorname{ack}(23,12),\qquad H=10A.
$$

**Theorem.** If a list of $H$ integers has an integer-square average on every nonempty consecutive sublist, all its entries are equal. In particular, an infinite integer sequence is constant if every consecutive average of lengths $1,\ldots,H$ is an integer square.

The second assertion is exactly the positive answer to question (2) in Victor Wang's 2013 post, and the first answers question (1) with $N=K=H$. The bound is explicit but enormous. The least possible $K$ is not determined.

## 2. External input

We use the `Lang` component of the [AAC UniformBombieriLang statement at commit 91ea0fd91b5f](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/statements/UniformBombieriLang.lean). In the specialization needed here, a closed subset of affine $s$-space over $\mathbb C$ cut out by polynomials of degree at most $s$ has its rational-coordinate points covered by at most $\operatorname{ack}(23,s+1)$ irreducible closed subsets, each of which does not dominate a positive-dimensional general-type function field in the sense of the declaration.

Indeed, take the algebraically independent set of parameters to be empty, and the intermediate field to be the image of $\mathbb Q$ in $\mathbb C$, of rank one over the empty-parameter base. The `Dominates` predicate can use any auxiliary degree bound, not necessarily $s$. Thus a dominant rational map induced by finitely many rational functions of affine coordinates fits its definition, by taking the generic point in the function field and a common denominator.

The published statement file contains a placeholder. The source of the certified external proof is Andrew Sutherland's [bridge from lsernau/abc-lean](https://math.mit.edu/~drew/abc-lean/bridges/src/Bridges/UniformBombieriLang.lean), with the exact claim and independent comparator verification documented [here](https://math.mit.edu/~drew/abc-lean/bridges/). That report, dated 20 December 2026, records success with just `propext`, `Classical.choice`, and `Quot.sound`. In particular the bridge derives this component from `bombieri_lang_uniform_cover`, whose smaller Ackermann bound is increased by monotonicity. We use this external verification record; we did not replay its large proof export on our machine or mechanically connect it to the present application.

The general-type definition in the AAC statement uses a finitely generated function field, a transcendence basis, its dual derivations, and rational coefficients of pluricanonical forms regular in every DVR containing the constant field. A smooth projective general-type model supplies this condition: take pluricanonical sections with algebraically independent ratios. The properness of the model gives a center for each such DVR, and regularity of the sections in smooth local coordinates gives the requested determinant representations.

## 3. The nine-anchor covering lemma

Let $P\subset\mathbb Q^2$ be a finite set whose two coordinate projections are injective. Suppose that for every pair $(x,y),(u,v)$ of points in $P$ the product $(x-u)(y-v)$ is a rational square. Fix nine distinct anchors $(u_i,v_i)\in P$.

Consider the cover $X\subset\mathbb A^{11}_{\mathbb C}$ defined by

$$
z_i^2=(x-u_i)(y-v_i),\qquad 1\le i\le 9.
$$

Every point of $P$ lifts to a rational-coordinate point of $X$. The projection $X\to\mathbb A^2$ is finite. The nine square classes are independent in $\mathbb C(x,y)^\times/\mathbb C(x,y)^{\times2}$, since valuation at $x=u_i$ detects exactly the $i$th class. The coordinate algebra is free over $\mathbb C[x,y]$, with basis the squarefree monomials in the $z_i$, and its generic fiber is the degree-$2^9$ field. It therefore embeds into this field and is a domain. In particular, $X$ is integral.

### 3.1. Excluding general-type pieces

Write $w=z_1\cdots z_6$. The function field of $X$ contains the subfield

$$
L=\mathbb C(x,y,w),\qquad
w^2=F(x)G(y),\quad
F(x)=\prod_{i=1}^6(x-u_i),\quad G(y)=\prod_{i=1}^6(y-v_i).
$$

This subfield is general type. On $\mathbb P^1\times\mathbb P^1$ the branch divisor consists of six distinct vertical and six distinct horizontal fibers. Blow up their 36 ordinary intersections, and let $E$ denote the sum of exceptional divisors. The strict transform of the branch divisor is smooth with mutually disjoint components, of class $\pi^*\mathcal O(6,6)-2E$. The blown-up surface has canonical class $\pi^*\mathcal O(-2,-2)+E$. Consequently its smooth double cover has canonical class the pullback of $\pi^*\mathcal O(1,1)$, which is big. Its function field is $L$. The subfield is generated by polynomial functions of the affine coordinates of $X$, so $X$ dominates it in the AAC sense.

By Section 2 (with $s=11$), the rational-coordinate points of $X$ lie in at most $A$ irreducible closed pieces. A two-dimensional piece would be $X$ itself and hence dominate $L$, which is excluded. A one-dimensional piece whose smooth projective normalization has genus at least two dominates its own general-type function field, generated by its coordinates, which is also excluded. The remaining pieces are points or curves of genus at most one.

### 3.2. Low-genus pieces project to Möbius graphs or a single point of $P$

We adapt the ramification and bidegree technique of Andreas Bernhard, [Rational Distances Between Two Planar Point Sets, §3, v8](https://certxiv.org/abs/certxiv:2612.00060v8) (22 December 2026). His work treats ordinary planar distances using conjugate coordinates; the split coordinate condition here has no conjugacy restriction. We credit this earlier geometric method. The following count is for the present cover.

Let $Y$ be the smooth projective normalization of a curve piece of genus at most one. If either coordinate projection is constant, at most one point of $P$ is in its image. Otherwise, let $C$ be the image curve in $\mathbb P^1\times\mathbb P^1$, with normalized coordinate maps of degrees $m,n\ge1$, and let $d$ be the degree of the induced map from $Y$ to the normalization of $C$. Put $b=\max(m,n)$ and interchange the roles of the coordinates if needed so that $m=b$. Write $f,g$ for the coordinate functions on $Y$.

Add the anchor $(\infty,\infty)$ as a tenth marked pair. For each finite anchor, $(f-u_i)(g-v_i)$ is a square in the function field of $Y$. For any point of $Y$, if a coordinate has a pole, choose a finite label avoiding the finite value (if any) of the other coordinate. This shows that the two pole orders, with zero used for the absence of a pole, have equal parity. The evenness of the product divisor then implies that the multiplicities at every pair of marked fibers are equal modulo two, also for the infinite pair.

The total ramification of the map $f:Y\to\mathbb P^1$ is

$$
R=2db+2g(Y)-2\le 2db.
$$

The ten marked fibers have total degree $10db$. For an index $e\ge2$, the contribution $e$ of a non-simple point is at most $2(e-1)$. Thus at least $10db-2R\ge6db$ points in the marked fibers are simple. Parity forces every such point to lie over the corresponding marked pair on $C$.

Let $\mu_i$ be the multiplicity of $C$ at the $i$th marked pair, using zero if it is absent, and let $S=\sum\mu_i$. The number of branches of $C$ there is at most $\mu_i$, and each normalized branch has at most $d$ inverse images on $Y$. Hence $dS\ge6db$ and $S\ge6b$.

The arithmetic genus of a curve of bidegree $(m,n)$ is $(m-1)(n-1)$ (the order of the two degrees is immaterial here). At a plane-curve singularity of multiplicity $\mu$, the genus drop is at least $\mu(\mu-1)/2$. The geometric genus is nonnegative, giving

$$
\sum_i\mu_i(\mu_i-1)\le2(m-1)(n-1)\le2(b-1)^2.
$$

Cauchy–Schwarz then gives $S^2/10-S\le2(b-1)^2$. If $b\ge2$, substituting $S\ge6b\ge12$ by monotonicity yields $8b^2-10b-10\le0$, impossible. Therefore $m=n=1$.

It follows that $C$ is the graph of a nondegenerate fractional linear transformation $T$ of $\mathbb P^1$. Its ten marked multiplicities are each zero or one and $S\ge6$, so at least five finite anchors lie on its graph. Three distinct rational input/output pairs with both projections injective determine a unique Möbius map in $\operatorname{PGL}_2(\mathbb Q)$: send each triple to $0,1,\infty$ by its rational fractional linear map and compose the inverse maps. Therefore $T$ is defined over $\mathbb Q$.

**Nine-anchor conclusion.** For any nine anchors in $P$, the set $P$ is covered by at most $A$ pieces of the following types: a singleton, or the intersection of $P$ with the graph of a rational Möbius transformation containing at least five of the nine anchors. Enlarging each projected curve piece to its full intersection with the graph and dropping empty pieces does not increase the number of pieces. This is the mathematical covering statement represented by `NineAnchorCover A` in the Lean reduction.

## 4. From the covering lemma to constancy

### 4.1. Gluing

Suppose $|P|\ge10A$. For one choice of nine anchors, the covering lemma gives a piece with at least ten points. This must be a graph $T$. Choose nine of its points as new anchors. Every graph piece in the new cover shares at least five points with $T$, so it equals $T$: two distinct Möbius transformations can coincide on at most two inputs. Hence at most $A$ points lie off $T$, and $|P\cap T|\ge9A$.

Now take any nine anchors in $P$. If the new cover contained no graph equal to $T$, each piece would cover at most two elements of $P\cap T$, contradicting $9A>2A$. Thus at least five of **every** nine anchors lie on $T$. Five exceptions would allow choosing nine anchors containing those five, a contradiction. At most four points of $P$ lie off $T$.

### 4.2. Apply to partial sums

For a length-$H$ list as in the theorem let $s_0=0$ and $s_j=a_1+\cdots+a_j$. Every $a_i$ is a nonnegative integer square. If one is zero, the length-two average with a neighbor shows the neighbor is zero (otherwise 2 would be a rational square); this propagates throughout the list. Otherwise all entries are positive and $s_j$ strictly increases.

For $P=\{(j,s_j):0\le j\le H\}$, both coordinates are injective and

$$
(j-i)(s_j-s_i)=(j-i)^2\left(\frac{s_j-s_i}{j-i}\right)
$$

is a rational square for every pair. By the gluing argument all but at most four positions lie on one rational Möbius graph. Since $H\ge29$, five disjoint six-position runs are available, at least one entirely on the graph.

Write $T(x)=(ax+b)/(cx+d)$ with $ad-bc\ne0$. Let $p_i=ci+d$. For the first four positions $i=t,t+1,t+2,t+3$ in such a run, compare the nonzero square slopes from each $i$ to the common endpoint $j=t+4$. The slope is $(ad-bc)/(p_i p_j)$, so $p_i/p_t$ is a nonzero rational square. The four values $p_i p_t$ are then rational squares in arithmetic progression. By the [Fermat–Euler theorem on four squares](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/4squarearithprog.pdf) the progression is constant. Since $p_t\ne0$, this implies $c=0$.

The entire six-position run is consequently collinear, so five consecutive entries have the same integer-square value $m$. If an immediately adjacent entry $v$ exists, the three windows of lengths $6,3,2$ containing it and respectively $5,2,1$ of the constant entries have averages

$$
m+(v-m)/6,\qquad m+(v-m)/3,\qquad m+(v-m)/2.
$$

Together with $m$ these are four rational squares in arithmetic progression. Therefore $v=m$. Induction in both directions makes the whole list constant. Applying this finite theorem to consecutive length-$H$ windows proves the infinite assertion. $\square$

## 5. Formal verification and scope

The companion `MO152689_Reduction.lean` is a verified **reduction**. The final `MO152689.third_round_bound` and `MO152689.third_round_reduction` have the explicit hypothesis

```lean
(h : NineAnchorCover (ack 23 12))
```

The latter conclusion is the precise [upstream Lean target](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-152689.lean), including all quantifiers. A proof of that one covering hypothesis using the external Lang result and the geometric arguments in Section 3 would close the Lean proof. The formalization verifies the numerical inequality, uniqueness and gluing, rational-square arithmetic including Fermat–Euler, and the explicit bound and reduction. It uses no new axioms, `sorry`, or `native_decide` in the checked file. The local log has exit code 0 and only the three standard Lean axioms in its printed dependency lists. This is not a submitted or accepted Left to Solve proof.

A separate theorem `reduction_to_nine_anchor_cover` also verifies an alternative larger-bound reduction eliminating the use of the four-square theorem by deriving a long-square-AP bound from the same geometric covering hypothesis.

The direct DVR argument for the six-root subfield in the Chinese independent review provides an additional mathematical way to verify the general-type input. Further finite-window cutoffs and exception-count optimality claims from earlier drafts are outside the present publication. We make no claim of optimality, priority over the earlier complete manuscript, or platform credit.


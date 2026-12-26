# A379817: four Stirling identities, the missing initial row, and parameter extensions

Research manuscript, 2026-12-26. Prepared using GPT-6.3 Astra High, with independent arithmetic checks. Not yet Lean-formalized or peer reviewed. The original [OEIS entry](https://oeis.org/A379817) and [Left to Solve](https://lefttosolve.com/p/oeis-a379817) ask for four identities. The manuscript gives proofs and identifies the exact missing initial data in the fourth.

## Contributions and scope

Write $B_m(n)=b(2^m(2n+1))$, where $b$ is A329369. Let $X_n(j)$ count partial permutation matchings with $j$ pending rows of the binary prefix of $n$. Then

$$B_m(n)=\sum_{j=0}^{\min(m,w(n))}((j+1)!)^2 S(m+2,j+2)X_n(j),$$

where $S$ denotes Stirling numbers of the second kind. Signed Stirling inversion gives $f(n,k)=((k+1)!)^2X_n(k)$ and the four identities. The fourth is true for all admissible indices **if and only if** the unspecified first row is initialized by $c(1,1)=1$ and $c(1,i)=0$ for $i>1$. Equivalently, extend the odd-row recurrence to parent $n=0$. Without a first-row condition, the universal reading of the fourth identity is false (already at $n=1,k=0$). This also addresses the equivalent general formula in [A329369](https://oeis.org/A329369), conjecture 9.

The companion paper extends the operators to a parameter $\lambda$ with $g_h=h(h+1)+\lambda$ and $P_j=\prod_{h=1}^j g_h$. It gives explicit inverse calibration coefficients, their exact denominators, singular cases, and a unimodular reduction of the full prefix-suffix matrix to diagonal entries $P_0,\dots,P_{\min(p,q)}$ (Smith form for nonnegative integer parameters). At $\lambda=0$ the nonzero entries are $j!(j+1)!$.

The included independent checker uses direct permutation enumeration, exact rational elimination and finite tests. An additional independent arithmetic implementation checked the inversion identity and corrected fourth recurrence for 1,280 pairs with $0\le n<256$.

## Prior work and priority

The first three formulas for all-ones words are short consequences of known results, not claims of first discovery: Ehrenborg–Steingrímsson, [The Excedance Set of a Permutation](https://www.ms.uky.edu/~jrge/papers/Excedance.pdf), and Bényi–Hajnal, [Combinatorial Properties of Poly-Bernoulli Relatives](https://arxiv.org/abs/1602.08684), especially Theorems 2(i) and 12(ii). The second proof uses Ehrenborg–Steingrímsson Proposition 2.5. Ma–Zhang's [binary Stirling row-edge preprint](https://doi.org/10.5281/zenodo.24446052) explicitly leaves A329369 conjectures 8–10 outside its scope. The closely related $\lambda=1$ case A379819 has prior [Lean work #132179](https://github.com/lefttosolve2/open-math-agents/pull/132179), using a similar raising/lowering method; we credit that method and do not claim novelty for the neighboring theorem or general operator viewpoint. The candidate additions are the arbitrary-prefix identity, exact missing initialization for conjecture 4, and explicit parameter/denominator/Smith-form results. No identical earlier complete result was found in the searched literature, but global priority is not established.

The current catalogue Lean target is reflexivity, not any of the conjectures ([review #136048](https://github.com/lefttosolve2/open-math-agents/issues/136048)); this note is not a proof submission to that target or a claim of awarded points.

- [Main proof (Chinese)](PROOF-zh.md)
- [Parameter and matrix extensions (Chinese)](EXTENSIONS-zh.md)
- [Independent checker, Python 3.10+](verify_A379817.py)
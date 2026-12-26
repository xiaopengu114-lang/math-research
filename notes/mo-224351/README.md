# Weighted Simsun sums: exact formula and sharp asymptotics (MO224351)

Research note, 2026-12-26. Prepared using GPT-6.3 Astra High with an independent arithmetic cross-check. This is a mathematical manuscript, not a Lean-certified result, peer-reviewed paper, or claim of first solution of the catalogue problem.

## Statement

For the recurrence in [MathOverflow 224351](https://mathoverflow.net/questions/224351/weighted-sum-of-the-simsun-andre-permutations), write

$$A_p=\sum_{k=0}^{p} c_{2p,k}(2p-2k-1)!!,\qquad (-1)!!=1.$$

The manuscript derives a finite explicit formula using Stirling numbers and Gaussian moments (Theorem 2), a saddle-point expansion with a relative remainder of order $O(p^{-2})$ after its first correction (Theorem 1), and an explicit upper bound $U_p$ for every $p\ge1$ such that $U_p/A_p\to1$ (Theorem 3). In particular,

$$\lim_{p\to\infty}\frac{(\log p)^2}{p^3} A_p^{1/p}=\frac{8}{e^3}.$$

Methods: use the known bivariate generating function of Chow and Shiu, take Gaussian moments, apply Fourier periodization to obtain a uniform dominant-pole estimate, then apply a moving-saddle Laplace expansion with controlled tails. The finite formula was independently cross-checked against the original recurrence by exact integer arithmetic for all $0\le p\le64$. The included checker also performs direct permutation enumeration through $n=8$ and numerical (not interval-certified) asymptotic/bound tests through $p=1024$.

## Scope and credit

The original question asks for an evaluation or sharp upper bound. Its comment already observes divergence in special cases; [Lamb-Stephen, issue #316234](https://github.com/lefttosolve2/open-math-agents/issues/316234) and [PR #317402](https://github.com/lefttosolve2/open-math-agents/pull/317402) establish the prior two-sided order bound and zero radius of convergence. We do **not** claim novelty for those conclusions. Our candidate additional contributions are the exact finite formula, sharp constant, relative asymptotic with correction, and ratio-one upper bound. The literature search found no identical earlier result; this does not establish global priority. The existing Left to Solve formal statement concerns a different finite identity and is marked mis-stated ([review #122138](https://github.com/lefttosolve2/open-math-agents/issues/122138)); the manuscript is not a submission to that old target. Independent mathematical review is welcome.

- [Complete proof (Chinese)](PROOF-zh.md)
- [Reproducible arithmetic/numerical checker (Python 3.11+)](check_MO224351.py)
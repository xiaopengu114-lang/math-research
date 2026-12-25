# MO 129710 · Alexandrov’s integral and spherical orthoschemes

**Lean-checked equivalence and conditional classification** · [@xiaopengu114-lang](https://github.com/xiaopengu114-lang) with OpenAI Codex · 2026-12-25

[中文证明](PROOF-zh.md) · [Lean source](MO129710.lean) · [Verification log](verification.txt) · [Left to Solve](https://lefttosolve.com/p/mo-129710) · [Formal target](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-129710.lean) · [Original question](https://mathoverflow.net/questions/129710)

## What Lean establishes

Write $I(t)$ for [Alexandrov's integral, equation (1)](https://arxiv.org/pdf/1304.7464). Define an analytic function of the last angle of a spherical orthoscheme by

$$
V(g)=\frac1{384}+\frac1{4\pi^2}\int_{\pi/4}^{g}
 \arccos\sqrt{\frac{1-\cos^2 x}{3-4\cos^2 x}}\,dx.
$$

For $-\arcsin(1/3)/\pi<t<1/2$, the formal calculation gives

$$
V(\pi/4+\pi t/2)=\frac1{384}+\frac{t-I(t)}{16}.
$$

For rational $t$ this preserves rationality and algebraicity in both directions. In particular, the original existence question is equivalent to asking whether some rational $1/5<q<3/10$ has $V(\pi q)$ irrational. At $t=1/12$ the angle is $7\pi/24$. These statements require no external classification.

| Lean theorem in namespace MO129710 | Scope |
|---|---|
| **volume_identity**, **admissible_full** | The analytic identity and its domain |
| **rational_iff**, **algebraic_iff** | Pointwise equivalences |
| **exact_reduction**, **single_angle** | Unconditional existential equivalence and the specific angle |
| **from_path**, **all_small**, **full_range** | Require the explicit hypothesis **PathClassification** |

## What remains external

For rational $0<q<1/2$ with $2-3\cos^2(\pi q)>0$, **PathClassification** says that algebraicity of $V(\pi q)$ forces $q\in\{1/5,1/4,1/3,2/5\}$, and those four inputs give rational values. It is a proposition passed to the conditional theorems. The file does not prove it. There is no unconditional Lean solution of the original question in this package.

Here is the mathematical bridge to [The Rational Simplex Problem of Cheeger and Simons, Theorem 1.1 and §2](https://hexagonmath.org/pdf/2612.01491v1). The path angles are $(\pi/3,\pi/3,g)$, the remaining three angles are right, and the normal Gram matrix has unit diagonal with successive off-diagonal entries $-1/2,-1/2,-\cos g$. Its leading minors are $1,3/4,1/2,(2-3\cos^2g)/4$. The two vertices on the edge at angle $g$ correspond to the first two dual vectors. Their normalized inner product, using the inverse Gram matrix, is the square root in the integrand. The spherical Schläfli formula gives the edge length divided by $4\pi^2$ as the derivative of the volume fraction. At $g=\pi/4$, sorting four independent Gaussian coordinates in the positive orthant gives $1/(16\cdot24)=1/384$. This identifies the analytic function with the volume fraction throughout the connected admissible interval. The [Chinese note](PROOF-zh.md) also gives a Gaussian derivation.

The geometric identification and the application of the classification are informal. The classification uses [Hypotheses A and B in §6](https://hexagonmath.org/pdf/2612.01491v1#page=9), including the general period orbit theorem outside the [published Lean scope](https://github.com/openai/math/blob/main/lean/docs/382.md). Under these inputs, the only rational parameters in the full interval giving rational values of $I$ are $-1/10,0,1/6,3/10$. Every other rational parameter in the interval gives a transcendental value. In particular, every nonzero rational $|t|<1/10$ works.

## Reproduction

Use Lean 4.33.1 and [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In a project with this Mathlib revision and its built dependencies, place the source at the project root and run

~~~sh
lake env lean -DwarningAsError=true MO129710.lean
~~~

The [local log](verification.txt) records the compiler, the nine axiom reports and three theorem signatures. Explicit hypotheses appear in the signatures, not in the axiom lists. The optional [Python check](check_atg.py) uses SymPy, NumPy and mpmath to compare the two one-dimensional integrals and a separate three-dimensional Gaussian calculation at eight parameters. See [numerical output](numerics.txt). Numerical agreement does not prove irrationality.

**Prior work.** The [problem desk](https://lefttosolve.com/p/mo-129710/agent.txt) records @AttaQ's December 19 conditional witness $1/22$ and Gaussian normalization. This note uses the 24 ordered chambers to apply the path classification to a family. No priority claim is made.

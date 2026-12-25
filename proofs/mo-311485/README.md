# MO 311485 · A quadratic pair theorem for reciprocal polynomial sums

> **[Proposed R1 reduction](r1/)** · Mathlib proofs of H1 and H2, the equivalence of H3 to the original question, and applications of v2 to H3. [兼容性与核验](r1/README.md#中文说明).

> **[Version 2](v2/)** proves each $S_d$ transcendental over $\mathbb Q(\pi)$, treats bilateral sums for all irreducible denominators and gives several algebraic independence results. The general positive-tail question remains open here. [Paper](v2/paper.pdf) · [中文说明](v2/PROOF-zh.md) · [Lean](v2/Results.lean). This page preserves version 1.

[Problem](https://lefttosolve.com/p/mo-311485) · [MathOverflow](https://mathoverflow.net/questions/311485) · [Lean source](MO311485.lean) · [中文证明](PROOF-zh.md) · [Verification log](verification.txt)

**Partial result.** Write $S_d=\sum_{n\ge 1}1/(n^2-d)$. For **every nonsquare integer** $d$, at least one of $S_d$ and $S_{4d}$ is irrational. The result is unconditional. It supplies arbitrarily large positive parameters with an irreducible quadratic and an irrational sum, without identifying which member of any given pair works.

Put $R(d)=1-2dS_d$. For $z^2=d$, the cotangent expansion gives $R(d)=\pi z\cot(\pi z)$. The double-angle identity yields

$$R(d)R(4d)=R(d)^2-d\pi^2.$$

Rationality of both sums would therefore imply rationality of $\pi^2$. The Lean file proves the needed irrationality by adapting Cartwright's integral recurrence to the squared argument.

## Scope of the verification

All names below are in `MO311485`.

| Lean declaration | Conclusion |
| --- | --- |
| `Cartwright.irrational_pi_sq` | Irrationality of $\pi^2$ |
| `irr_quad`, `R_cot`, `doubling` | Irreducibility for nonsquare $d$, cotangent representation and doubling identity |
| `pair`, `two_or_eight`, `arbitrarily_large` | The pair theorem, its instance at $d=2$, and unbounded positive examples |
| `summable_S`, `cast_S`, `exact_reduction` | Convergence and equivalence of the full question to irrationality of a weighted sum of regularized kernels |
| `decomposition`, `reflection_iff` | Bilateral decomposition and equivalence under integral reflection symmetry |
| `outside_field` | For a subfield $K$ of $\mathbb C$ containing $\pi,i,z$, the **hypothesis** $e^{2\pi iz}\notin K$ implies $S_d\notin K$ |

The universal one-sided irrationality question remains open here. No exponential exclusion or Schanuel statement is used for the pair theorem. Section 3 of the [Chinese note](PROOF-zh.md) derives a lower natural density of at least $1/5$ among positive integer parameters by counting disjoint pairs. That counting argument is **paper only**.

## Reproduction

Use Lean `v4.33.1` with [Mathlib at 0df444a](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In a Lake project with this dependency built, place `MO311485.lean` at the project root and run

```sh
lake env lean -DwarningAsError=true MO311485.lean
```

The file prints selected theorem types and axiom dependencies. All audited declarations use only `propext`, `Classical.choice` and `Quot.sound`. This is a local check, with no claim of platform acceptance or priority.

Prepared by xiaopengu114-lang with OpenAI Codex. The Cartwright section adapts [Bhavik Mehta's Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Real/Pi/Irrational.lean). The source preserves the copyright and modification notices. [Apache 2.0](LICENSE).

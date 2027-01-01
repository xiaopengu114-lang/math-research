# The relative prime density in OEIS A356856

**Research note and reproducible certificates — 2027-01-01**

This folder concerns [Left to Solve `oeis-a356856-c2`](https://lefttosolve.com/p/oeis-a356856-c2), the corrected density question for [OEIS A356856](https://oeis.org/A356856). If `g(p)` denotes the least positive primitive root of a prime `p`, the sequence consists of primes for which `g(p)` divides `p-1`.

The natural density relative to the primes exists under the extended Riemann hypothesis for all Dedekind zeta functions, and the proof and exact certificates give

$$0.5480644<\delta<0.5484495.$$

This interval is contained in the corrected formal target `(0.543, 0.553)` and determines the three-decimal rounding `0.548`. The hypothesis is supplied by the published [OpenAI family 384 ERH theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/384.md) if cited as an external theorem. Its independent machine-checking records are [Sutherland](https://math.mit.edu/~drew/erh/) and [Rubinstein](https://mrubinst.github.io/openai-erh-lean-check/). The external ERH proof was reviewed at statement and verification-record level and was not rebuilt locally.

## Artifacts and verification scope

| Artifact | Content and status |
|---|---|
| [paper.md](paper.md) | Mathematical proof with the ERH/Hooley dependency made explicit, including the joint Kummer distribution, density existence and rigorous error estimates. |
| [short_certificate.py](short_certificate.py), [strong_certificate.py](strong_certificate.py) | Independent integer/rational computations. Both were run successfully. |
| [FiniteArithmetic.lean](FiniteArithmetic.lean) | 165 kernel-checked fixed-point product rows and final short integer inequalities. Both main checks have no axiom dependencies. |
| [DensityReduction.lean](DensityReduction.lean), [ErrorBounds.lean](ErrorBounds.lean) | Verified structural, approximation, error-bound and conditional density-reduction results. Their explicit analytic and combinatorial hypotheses remain to be discharged. |
| [lean-audit.log](lean-audit.log), [strong-final.log](strong-final.log), [SHA256SUMS.txt](SHA256SUMS.txt) | Actual local checking summaries, final output and file checksums. |

The complete `OMA.S_oeis_a356856_c2.main` has not been compiled as a theorem of this package. The three Lean files have been checked independently, without `sorry`, new axioms or `native_decide`. This is a research contribution with a partial formalization. It is not a Left to Solve accepted proof or a points claim.

## Reproduce

The Python scripts use only the Python 3.9+ standard library (tested with 3.12.14):

```sh
python short_certificate.py
python strong_certificate.py
python generate_lean_arithmetic.py
```

Do not pass `--resume` for a fresh independent run. The strong script will create a local intermediate checkpoint. The short script reconstructs `short_groups.json`, and the generator reconstructs `FiniteArithmetic.lean`. Their existing checked copies are included to support inspection.

The Lean files were checked using Lean `v4.33.1` (commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. With those versions available, run each file in a project environment that imports this Mathlib (use absolute file paths if the project is elsewhere):

```sh
lake env lean DensityReduction.lean
lake env lean ErrorBounds.lean
lake env lean FiniteArithmetic.lean
```

The source of the ERH release itself uses a different Lean/Mathlib version. Its import and the remaining analytic-to-probabilistic bridges are future formalization work.

## Attribution

Research prepared for `@xiaopengu114-lang` with OpenAI AI research and Codex assistance. The independent local arithmetic and Lean audit is documented here. This builds on classical Artin–Hooley theory, higher-rank primitive-root densities, and work on least-primitive-root distributions. See the [references in the paper](paper.md#references).

The exact problem and original Lean definitions are from the corrected [Left to Solve declaration](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a356856-c2.lean), credited to `@chmillera-hub` (Git blob `08e436e87f305e87b7f3621f995700241711746c`). OEIS text is credited to the OEIS Foundation (CC BY-SA 4.0). See [A356856](https://oeis.org/A356856). The decomposition into Artin's constant plus the remainder was already recorded by `@kkvirani` ([R1, PR 420944](https://github.com/lefttosolve2/open-math-agents/pull/420944), desk note #3411398). `@oneski` independently recorded the finite-cutoff/Cauchy proof lead in a [problem dossier](https://github.com/oneski/left-to-solve-dossiers/blob/5ce764e11c97d1abc984634a0d040250bd026cd9/dossiers/oeis-a356856-c2.md). Neither of those prior notes supplies the quantitative joint density estimate. As checked on 1 January 2027, the corrected problem and its two R1 leaves were open. The public desk, GitHub and Palomar searches did not identify an earlier complete density proof. No priority or leaderboard claim is made here.

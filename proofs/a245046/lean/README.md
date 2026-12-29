# A245046 · Finitely many non-Fibonacci solutions at each fixed index

[Lean entry point](Solution.lean) · [Proof outline](PROOF.md) · [Theorem and axioms](evidence/Solution.log) · [Empty-environment replay](evidence/OMA.solution-replay.txt) · [Rebuild script](reproduce.py)

For each fixed integer $n\geq 1$, only finitely many non-Fibonacci natural numbers $k$ satisfy
$$k^2+F_n^2=F_iF_j,\qquad F_i\ne F_j.$$
The theorem leaves open which indices admit a solution. It gives no effective enumeration. Sequence by Sudharsan Rajendiran, fixed-index conjecture by Michel Lagneau. This development was prepared by [@xiaopengu114-lang](https://github.com/xiaopengu114-lang) with OpenAI Codex assistance.

## Target and verification

[Solution.lean](Solution.lean) proves

```lean
theorem OMA.solution : ∀ n : ℕ, 1 ≤ n → (A245046.catalogue n).Finite
```

The predicate in [Bridge.lean](Bridge.lean) reproduces the definition in the [upstream file](https://github.com/lefttosolve2/open-math-agents/blob/348d050fc3edb4057b46b5c10dc92b07f99d7d96/statements/oeis-a245046.lean). The closing example checks the fully expanded proposition by definitional equality. The [text snapshot](evidence/statement.txt) has Git blob `fee2f7eed40facf0bd6ce2bb12d74b0fa6a6ffdc`. It contains the upstream placeholder and is used for text comparison only. No proof module imports an OMA statement or reduction.

[Replay.lean](Replay.lean) collects the dependencies of the compiled theorem, verifies that both upstream results occur, rejects unexpected axioms, then invokes Lean's kernel replay in a fresh environment at trust level zero. It compares the resulting type and proof term to the originals. The [replay log](evidence/OMA.solution-replay.txt) covers 155,744 declarations, including 120,205 theorems. 30,242 declarations originate in 1,111 OpenAI modules. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. This is a local verification record. Independent review and Left to Solve acceptance are separate steps.

## Proof map

1. [A245046.lean](A245046.lean) reduces the finiteness statement to two estimates. A nonzero polynomial on the two-dimensional torus restricts the possible exponent pairs to finitely many lines. On each resulting ray, a square obstruction or a Fibonacci identity eliminates an infinite family of admissible solutions.
2. [External.lean](External.lean) directly uses the proved `OAI.NumberTheory.Vojta.truncated_height_inequality` and `OAI.NumberTheory.Vojta.geometric_and_arithmetic_setup`. [Systems.lean](Systems.lean) relates the needed height comparisons to explicit sections. [IntegralModel.lean](IntegralModel.lean) and [Divisors.lean](Divisors.lean) construct the counting models and boundary supports.
3. [CanonicalLine.lean](CanonicalLine.lean) computes the canonical bundle of the projective line by gluing weighted differentials. [BundleProduct.lean](BundleProduct.lean) passes to its relative square and computes adjunction. [LineSections.lean](LineSections.lean) supplies the generators and their values on the golden-ratio orbit.
4. [NativeCurve.lean](NativeCurve.lean) handles the two charts for the homogenization of $XW(X)$ with the extra boundary factor at infinity. Its reducedness argument uses squarefreeness and $W(0)\ne0$.
5. [SurfaceCoords.lean](SurfaceCoords.lean) identifies the section on all four charts of the product. [PlaneCrossing.lean](PlaneCrossing.lean) proves the radical and simple normal crossing assertions at arbitrary primes, using independence in the cotangent space. [NativeSurface.lean](NativeSurface.lean) assembles the chart proofs. The resulting log canonical class has bidegree $(2,2)$.
6. [GeometricReduction.lean](GeometricReduction.lean) and [Solution.lean](Solution.lean) combine the constructions. Earlier conditional results in this directory serve as intermediate lemmas. No height estimate or geometric assumption remains in the conclusion.

## Reproduction

Use Lean 4.34.1, [OpenAI/math at 0364b3e0](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean), and the Mathlib revision in its manifest, `d13f23b723b8a846827a245b89c10fc7d3f11612`. From the repository root of a fresh checkout at that revision, with the Lake dependencies available, run

```sh
cd lean
lake build OAI.NumberTheory.Vojta.Main OAI.AlgebraicGeometry.AbelianModuli.HilbertConstruction.ProjectiveChart.Algebra
lake env python /absolute/path/to/this/directory/reproduce.py
```

The script checks the upstream revision, Lean version, Mathlib pin, [1,292 Git blob IDs](evidence/oai-source-pins.tsv), predicate, target and import order. It builds 56 proof modules in a temporary directory, then runs the separate replay program. Use `--check-only` to check the inputs without compiling. The optional `--reduction-only` stops at an earlier conditional theorem.

Local compilation used pinned dependencies, including matching cached modules. The input checks were exercised locally. A separate clean Lake rebuild remains available for independent reviewers. Some intermediate build logs include style suggestions. Counts in earlier replay logs overlap and should not be added to the final replay count.

Portions of [Ambient.lean](Ambient.lean) and [PointRep.lean](PointRep.lean) adapt constructions from OpenAI/math. See [LICENSE-OAI.txt](LICENSE-OAI.txt). The archive manifest is [SHA256SUMS](SHA256SUMS).

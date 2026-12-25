# A000705 · Consecutive superior highly composite numbers

**Submitted by [@xiaopengu114-lang](https://github.com/xiaopengu114-lang)** · Proof integration and verification with OpenAI Codex (GPT-6).  
[中文证明与复现](A000705-证明.md) · [Left to Solve](https://lefttosolve.com/p/oeis-a000705) · [Review request #364895](https://github.com/lefttosolve2/open-math-agents/issues/364895) · [Pinned statement](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/statements/oeis-a000705.lean) · [Verification log](verification.txt)

If $m<n$ are consecutive superior highly composite numbers, there is a prime $p$ with $n=pm$. The definition allows ties at a positive real exponent. The checked conclusion of `A000705.fromOAI` is

```lean
∀ m n : ℕ, IsSHC m → IsSHC n → m < n →
  (∀ k, m < k → k < n → ¬ IsSHC k) →
  ∃ p : ℕ, p.Prime ∧ n = p * m
```

**Verification scope.** Nanoda accepted 134,290 declarations with zero errors, both in the assembled file and after reconstruction. The only permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. The final theorem has no Four Exponentials hypothesis. This is an external proof for independent review. Left to Solve's [standard submission rules](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/CONTRIBUTING.md) exclude the external library used here. No site acceptance or priority claim is made.

## Argument

1. Write $d(k)$ for the divisor count. The lines $L_k(t)=\log d(k)-t\log k$ for two consecutive maximizers $m,n$ intersect at a positive parameter between their supporting parameters. At the intersection a better line would have index strictly between $m$ and $n$. Maximizing over those finitely many indices would give another superior highly composite number.
2. Raising a prime exponent from $a-1$ to $a$ multiplies the objective by $(a+1)/(a p^t)$. These multipliers decrease strictly. At a shared maximum the differing exponents therefore differ by one and satisfy $p^t=(a+1)/a$.
3. For rational $t=r/s>0$, the identity $p^r a^s=(a+1)^s$ forces $a=1$ and $p=2$. For irrational $t$, a second distinct tied prime $q$ makes all four exponentials from $(\log p,\log q)$ and $(t,1)$ rational. Each pair is linearly independent over $\mathbb{Q}$, contradicting the four exponentials theorem. Thus exactly one prime changes by one step. This resolves the collision condition [R1.H2](https://lefttosolve.com/p/oeis-a000705.R1.H2) for the full range $t>0$.

## Reproduce the complete proof

Use a fresh checkout of this directory. Download the [FourExponentials solution export](https://math.mit.edu/~drew/schanuel/exports/FourExponentials.solution.ndjson.zst) from [Andrew Sutherland's MIT verification page](https://math.mit.edu/~drew/schanuel/) into this directory. Use Node 24 and `nanoda_bin` from [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0). With Nanoda on PATH run

```sh
node restore.cjs FourExponentials.solution.ndjson.zst
node verify.cjs
```

Alternatively pass the checker path as the argument to `verify.cjs`. After reconstruction, running `nanoda_bin check.json` directly performs the kernel check alone. The configuration prints `IsSHC`, both theorem statements and the axioms. The printer abbreviates proof bodies with an underscore. The full terms are in `joint.ndjson` (1,428,043,941 bytes). [SHA-256 values](SHA256SUMS.txt) include the original local export, which can be rebuilt separately.

## Trust boundary and attribution

- [A000705.lean](A000705.lean) proves the implication from Four Exponentials in Lean 4.33.1. [Audit.lean](Audit.lean) checks the target, H2 and H3 signatures. [Replay.lean](Replay.lean) replays these two local modules.
- [OpenAI's four exponentials proof](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/FourExponentials.lean) was exported from Lean 4.34.1. Its full MIT solution export is the unmodified prefix of the checked file.
- [join.cjs](join.cjs) combines the exported terms and appends 116 declarations including the application of the conditional theorem. [WithOAI.lean](WithOAI.lean) illustrates that application. The two library versions were checked together at the export level. This source adapter was not compiled as a unified Lean project.
- The connection with Four Exponentials is classical. See [Waldschmidt, pp. 1-7 to 1-8](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/LIL.pdf#page=10) and [OEIS A000705](https://oeis.org/A000705). Thanks to [Dugongue](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/statements/oeis-a000705.lean) for the statement, [Gallium71](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/reductions/oeis-a000705.R1.lean) for R1, [DPS0340](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/proofs/oeis-a000705.R1.H1.lean) for H1 and [joe-salamy](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/reductions/oeis-a000705.R1.H2.R2.lean) for R2. Additional sources include Lean, Mathlib and Formal Conjectures. [Apache 2.0](LICENSE.txt).

# OEIS A225106 — Finiteness of a set of prime-power sums

[@xiaopengu114-lang](https://github.com/xiaopengu114-lang) with OpenAI Codex · [中文证明](PROOF-zh.md) · [OEIS](https://oeis.org/A225106) · [Left to Solve](https://lefttosolve.com/p/oeis-a225106)

Let S consist of 1 and the powers of primes with exponent at least 2. Only finitely many elements of S are sums of two different elements of S. This proves finiteness without claiming that the six known terms exhaust the set.

[Full archive](https://github.com/xiaopengu114-lang/math-research/releases/download/a225106-v1/A225106-full.zip) · [Small archive](https://github.com/xiaopengu114-lang/math-research/releases/download/a225106-v1/A225106.zip) · [SHA-256](https://github.com/xiaopengu114-lang/math-research/releases/download/a225106-v1/SHA256SUMS.txt) · [Check log](verification.txt)

Start with the full archive for offline verification. Both ZIP files contain `proof-tail.ndjson`. This generated file is distributed with the release and is required by the verification scripts.

## Scope

- The theorem `A225106.fromOAI` in the joint proof has the [original conclusion](https://github.com/lefttosolve2/open-math-agents/blob/fd843e72e9a3636f6ce13ba7615a8a2f77a4029b/statements/oeis-a225106.lean) with no premise. The definition of `IsA025475` includes 1.
- The application uses the [reduction](https://github.com/lefttosolve2/open-math-agents/pull/207689) of @NONO6202 and [prime-square case](https://github.com/lefttosolve2/open-math-agents/pull/340006) of @charlesbreeze. I supply the 7/6 integer inequality from OpenAI's uniform real abc bound, specialize the reduction to a natural-number radical, and join the proof terms. See NOTICE.
- `A225106.lean` alone proves a conditional result from `ABCInput`. The joint proof applies it to `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` in [MIT's checked export](https://math.mit.edu/~drew/abc/#ClassicalABC). The prefix is byte-for-byte unchanged. The final statements and definitions are printed in verification.txt. The two releases of Mathlib use different lemma signatures. The linker keeps local copies under distinct names as needed.
- `A225106.abcSevenSixths` uses the product of distinct prime factors in place of the generic Mathlib radical in R1.H2. The two agree by Nat.radical_eq_prod_primeFactors. The root statement itself contains neither radical. The extra file `OriginalRadical.lean` records the separately compiled conditional derivation with Mathlib's generic definition. It is an alternative source file, not imported by the joint proof.
- This is an external proof. No platform acceptance or points are claimed. The source-level application WithOAI.lean is illustrative and has not been built in one unified upstream checkout.

## Recheck

Use Node.js 24 or newer and Nanoda 0.4.17. Start in a freshly extracted directory. The full archive includes the compressed upstream proof. For the small archive, first obtain [ClassicalABC.solution.ndjson.zst](https://math.mit.edu/~drew/abc/exports/ClassicalABC.solution.ndjson.zst) from MIT. Place it beside restore.cjs. No network is used by the scripts.

```sh
node restore.cjs
node verify.cjs /path/to/nanoda_bin
```

The first step checks the upstream file after decompression, checks the appended proof and constructs joint.ndjson. The second checks these digests and the checker settings, runs Nanoda and inspects the actual declarations and allowed axioms. The joint file requires about 1 GB of disk space. Verification can require several GB of RAM.

## Optional source rebuild

Use a separate fresh copy. Local Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474, [lean4export v4.33.0](https://github.com/leanprover/lean4export/tree/v4.33.0) built with that compiler. Add the current directory and all Mathlib build dependencies to LEAN_PATH. The upstream export comes from the Lean 4.34.1 build at d8a83e95 in openai/math. Rebuilding with a different environment may change export order and hashes.

```sh
node inflate.cjs
node compile.cjs
node rename.cjs
node --max-old-space-size=4300 join.cjs index
node --max-old-space-size=4300 join.cjs join
node --max-old-space-size=4300 join.cjs audit
nanoda_bin check.json
```

Run the last check on any rebuilt file even if the structural audit succeeds.

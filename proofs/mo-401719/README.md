# MO 401719 | No two Lagarias ratios coincide

**[@xiaopengu114-lang](https://github.com/xiaopengu114-lang)**, with OpenAI Codex (GPT-6). See the [two-page note](MO-401719.pdf), [Chinese mathematical proof](PROOF-zh.md), [the check log](verification.txt) and [credits](NOTICE).

The [fourth question on MathOverflow](https://mathoverflow.net/questions/401719/what-is-the-smallest-sequence-a-k-with-nondecreasing-frac-sigmaa-k-h-a-k) asks whether two distinct integers at least 2 can give the same ratio. The answer is **no**. This is the entire [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/statements/mo-401719.lean#L34-L44). The other questions in that post are outside this proof.

[Download the checked archives](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-401719-v1) · [Left to Solve](https://lefttosolve.com/p/mo-401719) · [Lean derivation](MO401719.lean) · [中文版](PROOF-zh.md)

## Mathematical argument

Put $H_n=\sum_{j=1}^n 1/j$ and let $\sigma(n)$ be the sum of the positive divisors of $n$. Let $K$ be the field generated over $\overline{\mathbb Q}$ by all complex logarithms of nonzero algebraic numbers. The [upstream result](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean#L169-L172) makes $e^\beta$ transcendental over $K$ for every nonzero algebraic $\beta$.

For $n\ge 2$ we have $1<H_n\le n<\sigma(n)$, so $c_n=(\sigma(n)-H_n)/\log H_n$ belongs to $K^\times$. Then $L(n)=c_n e^{-H_n}$. If $m\ne n$, the quotient $L(m)/L(n)$ is a nonzero $K$-multiple of $e^{H_n-H_m}$ and is transcendental over $K$. In particular it cannot equal one.

For any nonempty finite family of distinct indices choose a common denominator $D>0$ for the corresponding harmonic numbers. With $X=e^{-1/D}$, each ratio equals $c_n X^{D H_n}$. The exponents are distinct nonnegative integers and $X$ is transcendental over $K$. Comparing coefficients in a polynomial relation proves linear independence.

## Results in the checked export

All six names below are in namespace `MO401719`. None takes `ExpOverLog` as a premise.

| Name | Conclusion |
|---|---|
| `injective` | `∀ m n : ℕ, 2 ≤ m → 2 ≤ n → L m = L n → m = n` |
| `independent` | Linear independence of the ratios over `logField` |
| `independent_qbar` | Linear independence over all algebraic numbers |
| `quotient_transcendental` | Every quotient at distinct indices is transcendental over `logField` |
| `step_R2_H2` | The exact [second hypothesis of reduction R2](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/reductions/mo-401719.R2.lean) |
| `rational_exp` | Linear independence over `logField` for exponentials of distinct negated nonnegative rationals |

## Check the proof

Use Node.js 24 or later and the checkers from the [official Lean 4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0). No executable is included. All scripts operate on local files. Run the commands in a fresh extraction directory. The full archive contains `joint.ndjson` and `local.ndjson`. It needs no external proof data.

**Small archive only.** Download [ExponentialPowers.solution.ndjson.zst](https://math.mit.edu/~drew/schanuel/exports/ExponentialPowers.solution.ndjson.zst) from [MIT](https://math.mit.edu/~drew/schanuel/) next to the scripts and run the following once. The output file must not already exist.

```text
node restore.cjs ExponentialPowers.solution.ndjson.zst
```

**Either archive.** Run each checker separately. The proof file is about 1.53 GB. Give the checkers several GB of working memory. The included SHA256SUMS covers the small files. If `nanoda_bin` is on the PATH, omit its path argument. On Windows the executable is called `nanoda_bin.exe`.

```text
node targets.cjs
node inventory.cjs
node verify.cjs /path/to/nanoda_bin
con-leche --verified --jobs=6 joint.ndjson
leanchecker-paranoid --from-export joint.ndjson
```

The first two commands check the target excerpts and the file inventory. The next command verifies the file digests, enforces the supplied Nanoda configuration, checks the exit code and inspects the proof checker's output. You can also run `nanoda_bin check.json` directly. Nanoda 0.4.17 accepts 142,486 constants with zero errors. It allows only `propext`, `Classical.choice` and `Quot.sound`. Its pretty printer omits theorem bodies with an underscore. The bodies are present in the export. Con-leche accepts 137,843 records in verified mode. The record count groups inductive blocks and excludes the four `quot` entries. The constant count expands 2,210 blocks to 6,849 entries and includes those four. The Lean 4.36.0 paranoid kernel also accepted the independently reconstructed file.

The optional command `node targets.cjs PATH_TO_STATEMENT PATH_TO_R2` checks the two [original](https://github.com/lefttosolve2/open-math-agents/tree/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b) Git blobs and their text against `targets.json`. Use `statements/mo-401719.lean` and `reductions/mo-401719.R2.lean` in that order. This text check complements the Lean elaboration and the proof-term checks.

## Rebuild the local proofs

The compiled local modules use Lean **4.33.1** with [Mathlib at 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). Use [lean4export v4.33.0](https://github.com/leanprover/lean4export/tree/v4.33.0) built using that same Lean 4.33.1 compiler. Run from an environment whose `LEAN_PATH` resolves the pinned Mathlib and its dependencies. For instance, run `lake env node /path/to/compile.cjs NEW_DIR /path/to/lean4export` from an existing Mathlib project with that toolchain. An optional last argument gives the full path to `lean`.

```text
node compile.cjs NEW_DIR /path/to/lean4export
```

This creates a new directory, compiles `ExpInput.lean`, `MO401719.lean` and `Audit.lean`, uses `Replay.lean` to replay these modules against their imports and writes `NEW_DIR/local.ndjson`. The exact exporter arguments appear in `compile.cjs` and the log. Local proofs are parametrized by the [upstream proposition](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/Numerical/OverLog.lean#L10-L11) defined in `ExpInput.lean`. This interface supplies no proof and no new axiom. The original run reproduced the identical local export from a clean source directory.

## Rebuild the link

Use another working copy to keep the distributed artifacts intact. The following commands write intermediate files and replace any `proof-tail.ndjson` and `joint.ndjson` in the working directory.

1. Start with the full archive and run `node extract-base.cjs` to recover the original MIT export. Alternatively, run `node unpack.cjs /path/to/ExponentialPowers.solution.ndjson.zst`. Both require an absent destination file and check the published digest.
2. Use the supplied `local.ndjson` or copy in the rebuilt one. Check that both input NDJSON files are in the current directory.
3. Run the commands below. The index and audit use full node keys. The supplied hashes refer to the precise pinned exports.

```text
node --max-old-space-size=4096 join.cjs index
node --max-old-space-size=4096 join.cjs join
node --max-old-space-size=4096 join.cjs audit
node inventory.cjs
node verify.cjs /path/to/nanoda_bin
```

The prefix is the complete [MIT ExponentialPowers solution](https://math.mit.edu/~drew/schanuel/), generated with Lean **4.34.1**. It contains the [assembled theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean#L169-L172) used by [ExponentialPowers](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialPowers.lean#L17-L26). The local export and upstream export both use format 3.1.0. The linker reuses the upstream declarations, adds the required local ones and explicitly applies each of six proofs to `OAI.NumberTheory.Transcendence.Exponential.ExpOverLog.assembled`. It also keeps two reflexivity proofs, `logField_spec` and `expOverLog_spec`. The appended part consists of 48 declarations with no additional axioms.

The structural audit compares the final theorem types and proof applications with the local exports. It checks the definition of `L`, along with the exact types and bodies of 14 shared definitions, including `harmonic`, `ArithmeticFunction.sigma`, `Real.exp`, `Real.log`, `Complex.exp`, `Transcendental` and `LinearIndependent`. The two equality witnesses check the upstream [logarithm field](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Logs.lean#L31-L36) and `ExpOverLog` interface by definitional equality. Independent proof checkers validate the combined file, including all the upstream declarations.

`WithOAI.lean` records the corresponding six source-level applications for a unified [openai/math checkout](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). It was not built as a module in that checkout. The actual verified artifact is `joint.ndjson`. The joined export has been checked locally and is available for independent review. The [platform's ordinary proof-file import policy](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md) still applies. There is no claim of platform acceptance or priority.

## File identities

| File | Bytes | SHA-256 |
|---|---:|---|
| `ExponentialPowers.solution.ndjson` | 1,532,512,175 | `d8e2fd36bc8c5c7c614774a4962ec98801169bc0f10c1a8c0ba985288e228c98` |
| `local.ndjson` | 126,059,520 | `55487085495e74886bda7d89830f49715fce6a86bbcb2079ec0b34fc8cf40126` |
| `proof-tail.ndjson` | 257,546 | `30c4750cc9b0324de21e9a3bdaa207baa5d1110785bda68428cae2ba03fe5c97` |
| `joint.ndjson` | 1,532,769,721 | `d13713307d77cdc5b13a891a02e5428785f1dcdb368b3149e55144c72966d7f9` |

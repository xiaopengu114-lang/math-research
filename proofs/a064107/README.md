# A064107 · The continued fraction of exp(exp(1))

**@xiaopengu114-lang** with OpenAI Codex. [中文证明](PROOF-zh.md) · [OEIS](https://oeis.org/A064107) · [Left to Solve](https://lefttosolve.com/p/oeis-a064107) · [Pinned Lean target](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/statements/oeis-a064107.lean)

The expansion never terminates and its partial quotients are not eventually periodic. The closed declarations are `A064107.solution` and `A064107.transcendence`. This is an application of [OpenAI's arithmetic tensor geometry work](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean#L169-L172) and classical continued fraction theory. See NOTICE for attribution. Local verification is independent of any platform submission or award.

[Complete proof archive and checksums](https://github.com/xiaopengu114-lang/math-research/releases/tag/a064107-v1) · [Verification record](verification.txt) · [Lean derivation](A064107.lean)

## Recheck the closed proof

Download the [release archive](https://github.com/xiaopengu114-lang/math-research/releases/tag/a064107-v1) to check the proof offline. To run from this directory instead, first download the compressed export linked below into the same folder. The archive contains the unmodified [MIT-hosted compressed export](https://math.mit.edu/~drew/schanuel/exports/ExponentialPowers.solution.ndjson.zst) and the proof extension. Use Node.js 24 and Nanoda 0.4.17 from the [Lean v4.36.0 release](https://github.com/leanprover/lean4/releases/tag/v4.36.0). No binaries are bundled. Extract to a fresh directory. Allow approximately 1.6 GB of free disk space after extraction for the joint proof and several GB of RAM. Run the following from that directory.

```sh
node restore.cjs
node verify.cjs /path/to/nanoda_bin
```

On Windows supply the path to nanoda_bin.exe. The verifier checks the hashes, the checker configuration, the printed declarations, the allowed axioms and successful completion. Compare the output to verification.txt. Only propext, Classical.choice and Quot.sound are permitted. SHA256SUMS covers the distributed files.

## How the proof is assembled

- ExpInput.lean reproduces three definitions from [the upstream project](https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1). No proof is assumed as an axiom. A064107.lean proves the implication from ExpOverLog and proves the complete-quotient lemmas separately. Audit.lean checks the target type. The exact reference file has Git blob ID `bded7eae80c0d09ca76c0ca6fc0a8f13fe2ad64f`. The local definitions and goal are copied verbatim.
- The checked upstream export uses Lean 4.34.1. The local proof uses Lean 4.33.1 with [Mathlib 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474). In the two Mathlib versions some order lemmas such as add_le_add have different argument orders. The script rename.cjs gives these older local theorems unique names in compat.ndjson. All expression indices and all proof bodies stay unchanged. Unused declarations are pruned. The proof terms are joined at the export level. The prefix is unmodified. The extension applies the local theorems to ExpOverLog.assembled. The final checker sees the upstream proof as well as the new declarations. WithOAI.lean illustrates these applications at source level. It was not compiled in a unified upstream checkout.
- To rebuild the extension from source, use a fresh copy with the same Mathlib dependencies on LEAN_PATH, the current directory prepended to LEAN_PATH, Lean 4.33.1 on PATH, and [lean4export v4.33.0](https://github.com/leanprover/lean4export/tree/v4.33.0) built with that compiler on PATH. Allow several additional GB of scratch space. Run the following commands in that copy. A differently ordered export can change the hashes. Always check any rebuilt joint file with Nanoda.

```sh
node compile.cjs
lean -j 4 --run Replay.lean
node rename.cjs
node unpack.cjs
node --max-old-space-size=5500 join.cjs index
node --max-old-space-size=5500 join.cjs join
node --max-old-space-size=5500 join.cjs audit
nanoda_bin check.json
```

[MIT verification record](https://math.mit.edu/~drew/schanuel/) · [OpenAI theorem](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean#L169-L172) · [Prior application to the different sequence A159825](https://github.com/lefttosolve2/open-math-agents/issues/273786#issuecomment-7759011245)

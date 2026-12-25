# Perfect powers in square intervals and at distance two

[@xiaopengu114-lang](https://github.com/xiaopengu114-lang) with OpenAI Codex · [中文证明](PROOF-zh.md) · [Verification log](verification.txt)

[Download the proof archives and checksums](https://github.com/xiaopengu114-lang/math-research/releases/tag/power-gaps-v1). Both archives include `proof-tail.ndjson`, which is needed to restore the proof and is distributed with the release.

## Conclusions

- [A117896](https://lefttosolve.com/p/oeis-a117896). Only finitely many open intervals between consecutive squares contain three or more distinct perfect powers. For sufficiently large indices, two such powers in the same window must have exponents 3 and 5 in some order when written with prime exponents. See `GapProof.shape` and `GapProof.stewart`.
- [A088072](https://lefttosolve.com/p/oeis-a088072). Only finitely many terms have both neighbors composite. The estimate `GapProof.neighbors` works for arbitrary integer bases above one. The first conjunct, infinitude of the sequence, remains outside this proof.

[Statement 1](https://github.com/lefttosolve2/open-math-agents/blob/fd843e72e9a3636f6ce13ba7615a8a2f77a4029b/statements/oeis-a117896.lean) and [statement 2](https://github.com/lefttosolve2/open-math-agents/blob/fd843e72e9a3636f6ce13ba7615a8a2f77a4029b/statements/oeis-a088072.lean) supply the exact definitions. The earlier deduction by @perturbedmuffin (Left to Solve note #2984124) uses the two largest prime exponents of a triple. The estimate here also handles the limiting pair 3 and 7. The second claim is a special case of Pillai-type finiteness. See NOTICE for code and idea credits. No claim of priority, platform acceptance or points is made.

## Proof format

`Gaps.lean` gives both derivations with an explicit `ABCInput` parameter. The combined proof uses [MIT's verified export](https://math.mit.edu/~drew/abc/#ClassicalABC) of OpenAI's ClassicalABC unchanged as a prefix and applies each derivation to `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul`. The resulting theorems `GapProof.stewartClosed` and `GapProof.compositeNeighbors` have no abc hypothesis. The two Mathlib versions have different signatures for certain order lemmas. The linking script reserves fresh names for these older lemmas and keeps their proofs. The audit checks the local definitions and theorem applications. Nanoda checks the proof terms. Only propext, Classical.choice and Quot.sound are permitted.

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

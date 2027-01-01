# Reproduction

The local check used Lean 4.33.1 (commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6) and Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474, from formal-conjectures commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53. The file imports Mathlib only. The source includes its provenance for the vendored Fermat–Euler helper.

In a Lean environment with these dependencies (e.g. the existing Left to Solve pinned formal-conjectures checkout and its Mathlib cache), run:

```sh
lake env lean -DwarningAsError=true /absolute/path/to/MO152689_Reduction.lean
```

The same versions can be set up in this directory using the included lakefile and lean-toolchain. With elan and Lake installed, run `lake update`, `lake exe cache get` (if a compatible Mathlib cache is not already available), then `lake env lean -DwarningAsError=true MO152689_Reduction.lean`. This is a suggested standalone replay command; the recorded local run used the already cached, pinned Mathlib environment rather than a fresh dependency download.

Expected: exit code 0, no warnings, and the final two printed declarations

```text
'MO152689.third_round_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'MO152689.third_round_reduction' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Expected SHA-256 of checked source: `853646041d8eda6d26acb70f2fa5c87800f775c98692a348295a339f50d7e2f7`.

Expected SHA-256 of local compiler log: `a8be66215cc4ab15d834e69b86070de482d74675f46dba0693195f71feace981`.

The explicit hypothesis `NineAnchorCover (ack 23 12)` remains in the final theorems. This replay checks their implication, not a proof of the hypothesis or a standalone proof of the original problem. The external Uniform Bombieri–Lang result has its own [independent published comparator verification](https://math.mit.edu/~drew/abc-lean/bridges/), not part of this local replay.

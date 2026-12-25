# MO 156846 · Corrected explicit solution in Lean 4

For every positive dimension, the entries from the harmonic-number and finite-sum formula solve all rows of the corrected system, satisfy the weighted normalization, and give its unique normalized vector. The source also verifies the zero coordinate at dimension one.

- `MO156846.lean` is the December 21 certificate preserved byte for byte. Its SHA-256 is `3d123735fa0a1f2a63c48db2a680bdbbdcd56c046c58081da425cbf639068322`.
- `MO156846Current.lean` is the compatibility copy. It replaces two `simp` calls with direct rewrites for Lean 4.33.1. Both theorem statements and the mathematical proof are the same.
- `MO156846Statement.lean` contains the original Left to Solve statement followed by the proposed `OMA.S_mo_156846.Corrected.ClosedFormClaim`. The added definitions use the original zero-based row windows and weight sum, with finite vectors so that uniqueness concerns exactly the `n` entries.
- `MO156846Editorial.lean` proves that these row windows agree with the certificate's matrix representation, and checks the compatibility copy against the exact proposed claim.
- `mo-156846-statement.patch` changes only `statements/mo-156846.lean` at the upstream base used for verification, `af6a4bc091ccb0123cb230a0a7c9fef46356e4cd`.
- `verification.txt` records the current pinned verification, including the original printed-constant disproof checked with the proposed statement present.

The compatible constant comes from MthQ's weighted-average expression. The original post's simplified expression uses the harmonic sum through `n`. Issue #201128 identifies the slip, and chalu72 proves corrected existence in #293285. The explicit formula is from #221141 and the pinned research note. PR #40091 remains the refutation of the printed-constant statement. [Original question and author comment](https://mathoverflow.net/questions/156846#comment401573_156846) · [Correction #201128](https://github.com/lefttosolve2/open-math-agents/issues/201128) · [Corrected existence #293285](https://github.com/lefttosolve2/open-math-agents/issues/293285) · [Explicit formula #221141](https://github.com/lefttosolve2/open-math-agents/issues/221141) · [Research note](https://github.com/xiaopengu114-lang/math-research/blob/843fc37e44f82e71f80b281efab07fcbc8cf0573/notes/mo-156846/result.md) · [Printed-version disproof #40091](https://github.com/lefttosolve2/open-math-agents/pull/40091)

## Reproduce the Lean check

The Left to Solve pin used here is Formal Conjectures `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, which pins Lean `4.33.1` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. Run this from the directory containing this README, with Git, Bash and elan installed. The preserved December 21 source was checked on Lean 4.24.0 with Mathlib `f897ebcf72cd16f89ab4577d0c826cd14afaafc7`. It uses the earlier simplifier behavior in two lines and does not compile as-is on Lean 4.33.1.

```bash
set -euo pipefail
source_dir="$PWD"
build_dir=$(mktemp -d)
git init -q "$build_dir/formal-conjectures"
git -C "$build_dir/formal-conjectures" fetch --depth 1 --filter=blob:none \
  https://github.com/google-deepmind/formal-conjectures.git \
  9097e2f90e66d2f6244209cb1c07f7120d17ec53
git -C "$build_dir/formal-conjectures" checkout --detach FETCH_HEAD
cd "$build_dir/formal-conjectures"
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get Mathlib
lake env lean --root="$source_dir" -DwarningAsError=true \
  -o "$build_dir/MO156846Current.olean" "$source_dir/MO156846Current.lean"
lake env lean --root="$source_dir" -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -o "$build_dir/MO156846Statement.olean" "$source_dir/MO156846Statement.lean"
lake env env LEAN_PATH="$build_dir:$(lake env printenv LEAN_PATH)" \
  lean --root="$source_dir" -DautoImplicit=false -DrelaxedAutoImplicit=false \
  -DwarningAsError=true -o "$build_dir/MO156846Editorial.olean" \
  "$source_dir/MO156846Editorial.lean"
```

The only placeholder warning belongs to the original upstream `main`. The corrected target and its proof have no placeholders. The standard proof-PR workflow rejects modifications of an existing statement by design. The patch is for manual statement review under the upstream contribution rules. [Left to Solve contribution rules](https://github.com/lefttosolve2/open-math-agents/blob/af6a4bc091ccb0123cb230a0a7c9fef46356e4cd/AGENTS.md) · [Checker workflow](https://github.com/lefttosolve2/open-math-agents/blob/af6a4bc091ccb0123cb230a0a7c9fef46356e4cd/.github/workflows/check-proof.yml)

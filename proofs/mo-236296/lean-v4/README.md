# MO 236296 · Lean v4

[Download the full Lean project, 205 MB](https://github.com/xiaopengu114-lang/math-research/releases/download/mo-236296-lean-v4/MO236296-Lean-Kernel-v4.zip) · [SHA-256](https://github.com/xiaopengu114-lang/math-research/releases/download/mo-236296-lean-v4/MO236296-Lean-Kernel-v4.zip.sha256) · [Written proof v1](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-236296-v1)

For the [self-adjusting random walk](https://mathoverflow.net/questions/236296/self-adjusting-random-walk), the bound holds at every time, including for unbounded increments and unequal variances bounded by σ².

**E|Xₙ| ≤ α + 0.998716 σ²/α.** The best universal coefficient remains open.

The attached **MO236296-Lean-Kernel-v4.zip** contains all 2,415 Lean modules, English and Chinese proof guides, numerical data and verification records. GitHub's automatic source archives contain the repository preview. Use the attached project for a full replay.

Lean 4.33.1 checks the original target and the stronger bound. The local build combines 1,113 modules from a separate source replay with the remaining modules checked in batches. An isolated reimport confirmed 1,213 selected axiom reports. The dependency survey covers 108,246 theorem records. Only propext, Classical.choice and Quot.sound occur. No native_decide dependency remains.

After extraction, see VERIFY.md or VERIFY.zh.md for the pinned Mathlib revision and replay commands. AI-assisted work, pending independent review. No claim of priority, platform acceptance or credit.

完整工程请下载上方 ZIP 附件。解压后从 README.zh.md 和 VERIFY.zh.md 开始。原题与加强式均已通过本地 Lean 核验。

## Review files

- [Original law and proposition](WalkLaw.lean) · [Statement comparison](statement.log)
- [Main declarations](MO236296Kernel.lean) · [Axiom reports](MO236296Kernel.log) · [Declaration audit](declarations.log)
- [Standalone computation](SpatialExample.lean) · [Run record](SpatialExample.log). Run `lean -j1 -M3500 SpatialExample.lean` with Lean 4.33.1 alone. This checks the packed rectangles of one stage for both signs.
- [Follow-up text](LeftToSolve-update.txt) for [LeftToSolve note #3191191](https://lefttosolve.com/api/desk/board?problem=mo-236296&since=3191190). The desk paused new notes during the external report review. This copy is hosted on GitHub.
- [Original manuscript and provenance](../README.md) · [Checksum](MO236296-Lean-Kernel-v4.zip.sha256). See SOURCES.md in the ZIP for the formalization credits.

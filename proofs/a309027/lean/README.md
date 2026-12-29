# OEIS A309027 · Complete Lean proof of the prime-power conjecture

**xiaopengu114-lang with OpenAI Codex · 29 December 2026**

For every integer $c$, if $12c^2+4c+3$ is a prime power, it is a prime. This is the exact [Left to Solve statement](https://github.com/lefttosolve2/open-math-agents/blob/d55406a94363a74a2c5d21a41fd2925f7405db4d/statements/oeis-a309027.lean) for [OEIS A309027](https://oeis.org/A309027). The stronger paper result about arbitrary composite bases is outside this Lean theorem. Whether there are infinitely many prime values remains open.

**Local verification passed.** [Main.lean](Main.lean) defines `OMA.solution`. [CheckTarget.lean](CheckTarget.lean) checks its exact type and axioms. The eleven proof modules were rebuilt in a clean output directory. Their compiled hashes matched the earlier build on the same machine. The [empty kernel replay](evidence/kernel-replay.txt) at trust level 0 accepted **119,735 declarations including 93,315 theorems**, with only `propext`, `Classical.choice` and `Quot.sound`. The [audit](Audit.lean) also rejects dependence on catalogue statement and reduction namespaces. No platform acceptance or points are implied.

The [proof overview](PROOF.md) describes the descent, the exponent 7 obstruction and the finite sieve. The proof uses OpenAI's cyclic height inequality. The earlier paper package reports 118,491 declarations for that input alone. The present replay includes the application to the polynomial and all remaining steps of the prime-power theorem.

## Reproduction

1. Check the files in an extracted copy of the Lean archive with `python -I -B verify.py`. This command checks SHA-256 only. A checkout with automatic line-ending conversion may change hashes. Use the ZIP to recover the original bytes.
2. Use Lean 4.34.1, [Mathlib d13f23b7](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612) and [OpenAI/math 25d68c07](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean). See [mathlib-pins.txt](mathlib-pins.txt). The package contains the application sources and audit, with third-party dependencies supplied separately.
3. With the compiled imports on `LEAN_PATH`, run `python -I -B verify.py --lean /absolute/path/to/lean`. This optional wrapper builds in a fresh temporary directory and runs the audit. The recorded runs used the Windows toolchain and commands below. The manifest of historical upstream spectral sources is informational. The audit computes the actual root dependency closure afresh.
4. Compare the result with [the target check](evidence/CheckTarget.log), [verification summary](evidence/verification-summary.txt) and [kernel replay](evidence/kernel-replay.txt). The final line should be `Fresh kernel accepted OMA.solution`. Binary hashes can differ between platforms.

## Attribution

The norm descent in [Small.lean](Small.lean) adapts [Cameron-Lyons #174323](https://github.com/lefttosolve2/open-math-agents/pull/174323). [Cube.lean](Cube.lean) adapts [lennyRug #228950](https://github.com/lefttosolve2/open-math-agents/pull/228950). The two proofs are compiled with independent names and imports. The upstream [license](third-party/LeftToSolve-LICENSE.txt) and [notice](third-party/LeftToSolve-NOTICE.txt) apply to the reused material.

Earlier work includes [JeremyDevs #45710](https://github.com/lefttosolve2/open-math-agents/pull/45710), [Value-DD #61542](https://github.com/lefttosolve2/open-math-agents/pull/61542), [damred's separate cube proof #295483](https://github.com/lefttosolve2/open-math-agents/pull/295483) and [thehalvo's note #586912](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=586911) reporting exclusions for arbitrary bases at prime exponents 7–997 on 30 November. The four-ratio construction follows [Pullagurla §4.6](https://doi.org/10.5281/zenodo.25649454). The formal proof uses its own local bounds and finite computations. See also [the earlier paper note #3316559](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=3316558). No priority claim is made.

## 中文核验说明

本次核验的目标是完整母题，覆盖正、负和零三种整数取值。11 个证明模块在空构建目录中重新编译，产物哈希与原构建一致。信任级别 0 的空环境内核重放接受了 `OMA.solution` 的 119,735 个依赖闭包声明，其中有 93,315 个定理。仅使用标准三公理。这是本地核验结果，平台验收与计分另行确认。任意合数底数的加强版仍为纸面论证，无穷素值问题仍开放。


```lean
theorem OMA.solution :
    ∀ (c : ℤ) (v : ℕ),
      (v : ℤ) = 12 * c ^ 2 + 4 * c + 3 → IsPrimePow v → v.Prime
```

入口为 Main.lean。证明直接写明母题类型，所有归约均在本包内证明或从已公开成果逐条复制再编译。没有导入 Left to Solve 的题面或带未证明结论的归约模块。

### Windows 重建与核验

使用 Lean 4.34.1（commit 5045d0056413266e57c625dcd7c365b10e377c52），Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 和 openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2。Mathlib 传递依赖详见 mathlib-pins.txt。上游高度定理的历史源码清单见 upstream-spectral-modules.tsv，实际母题的依赖闭包由 Audit.lean 重新计算。

Windows PowerShell 版脚本接收 Base 参数。它指向包含以下三个目录的已装配环境。

- lean-4.34.1-windows（Lean 可执行文件位于 bin）。
- m434（该 Mathlib 版本含 .lake/build/lib/lean 和 .lake/packages）。
- verified434/lib（已构建的 OAI 模块，来自上述 openai/math 版本）。

脚本以参数或环境变量 A309027_LEAN_BASE 接收其路径，保留原缓存。首先补齐 Mathlib 的少量缺失模块，再从新目录构建本包的所有证明，最后检查精确类型并进行空内核重放。

```powershell
$env:A309027_LEAN_BASE = '<path to the existing work environment>'
.\build-mathlib.ps1
.\build.ps1 -BuildDir lib-replay
.\build.ps1 -BuildDir lib-replay -Module CheckTarget
.\audit.ps1 -BuildDir lib-replay
```

build-mathlib.ps1 在本包目录内制作 Mathlib 缓存副本，不写入原 Mathlib 树。build.ps1 的 lib-replay 目录应在首次核验时为空或不存在。Audit.lean 是独立检查程序，不是证明模块的导入项。

跨工作站复现时需要先取得相应版本的 Lean、Mathlib 和已构建的 OAI 高度定理依赖。OAI 源码来自 https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean 。本包没有重新打包第三方编译缓存。

### 证明组织

| 文件 | 内容 |
|---|---|
| Spectral.lean | 实例化上游 Global Shape.Local 定理 |
| Frame.lean、Arch.lean | 代数数比例的有限集合、共轭封闭和复绝对值估计 |
| Local.lean、OddLocal.lean、LocalFrame.lean | 素数处的赋值和 jet 分值，含 2、3 和底数素数三种特殊情形 |
| Height.lean | 严格推出 log(p^n) < 100（n ≥ 11） |
| Cube.lean | 指数 3 的 Mordell 曲线奇偶性排除 |
| Small.lean | 二次整数环范数归约，指数 5 和 7 排除 |
| Sieve.lean | 对有界底数的九组模数及掩码证书，Lean 内核检查 |
| Main.lean | 奇偶性、底数 3、素指数约化和完整母题 |
| CheckTarget.lean、Audit.lean | 与证明分离的类型和内核验证 |

### 来源和归属

- Left to Solve 公开归约 Cameron-Lyons，PR #174323。Small.lean 的范数归约保留其证明。https://github.com/lefttosolve2/open-math-agents/blob/d55406a94363a74a2c5d21a41fd2925f7405db4d/reductions/oeis-a309027.R1.H2.R1.lean
- lennyRug，PR #228950。Cube.lean 保留已合并的 Mordell 曲线奇偶性证明。https://github.com/lefttosolve2/open-math-agents/blob/d55406a94363a74a2c5d21a41fd2925f7405db4d/proofs/oeis-a309027.R1.H2.R1.H1.lean
- Value-DD（#61542）、damred（#295483）和 thehalvo（笔记 #586912）为早期归约、指数排除提供先行工作。
- OpenAI/math 的循环高度定理及原论文笔记 #3316559 中的几何构造，其中比值构造参考 Pullagurla，https://doi.org/10.5281/zenodo.25649454。
- 此形式化应用、有限掩码筛及指数 7 的模 491/41 衔接为本次工作。研究稿的其他更强断言并不在本包的 Lean 结论之内。

本包的母题针对素数幂，未形式化任意合数底数的更强陈述。

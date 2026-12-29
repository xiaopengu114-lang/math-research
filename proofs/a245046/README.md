# OEIS A245046 · 固定下标的有限性

**第二版 · 完整 Lean 证明**

对每个固定的正整数 $n$，满足 $k^2+F_n^2=F_iF_j$、$F_i\ne F_j$ 的非斐波那契自然数 $k$ 只有有限多个。这里没有断言有解的下标 $n$ 只有有限多个。

[完整源码与复现说明](lean/README.md) · [总定理](lean/Solution.lean) · [内核重放日志](lean/evidence/OMA.solution-replay.txt) · [证明说明](lean/PROOF.md) · [源码压缩包](A245046-Solution.zip)

总定理 `OMA.solution` 已消去第一版归约中的两项估计。Lean 4.34.1 在信任级别零的空环境中重放了 155,744 个声明，公理依赖只有 `propext`、`Classical.choice` 和 `Quot.sound`。这份记录由本地核验产生。平台的审核和记分状态请以 [Left to Solve](https://lefttosolve.com/p/oeis-a245046) 为准。

**English.** The [unconditional Lean proof](lean/Solution.lean) treats the fixed-index conjecture. Both height estimates used in the first draft are now proved using the pinned OpenAI/math development. The original files below document the earlier stage.

---

## 第一版存档


**v1 · 2026-12-29 · 公开初稿，待独立复核。** 本稿由 [@xiaopengu114-lang](https://github.com/xiaopengu114-lang) 发布。研究、写作和 Lean 形式化使用了 OpenAI Codex 辅助。公开记录用于标明本版本的内容和日期，尚未确认首创性。

[英文证明稿](PROOF.md) · [Lean 归约](A245046.lean) · [核验脚本](Audit.lean) · [核验输出](Audit.log) · [OEIS 原题](https://oeis.org/A245046) · [Left to Solve 题面](https://lefttosolve.com/p/oeis-a245046)

固定整数 $n\ge 1$。当 $F_i\ne F_j$ 时，方程 $k^2+F_n^2=F_iF_j$ 有多少个非斐波那契正整数解 $k$？英文稿提出一个有限性证明，引用截断 Vojta 不等式。这里不讨论有解的 $n$ 是否只有有限多个。

**Lean 进度**　已验证从两项算术估计到原题的推导。两项估计仍是显式前提。尚未向 Left to Solve 提交整题证明。

**English summary.** This AI-assisted draft proposes a proof for each fixed index. The Lean file verifies a reduction to two explicit arithmetic estimates. Both estimates remain to be formalized. Independent review is welcome, particularly for the normal-crossings and height calculations in Section 1 and the passage to real coefficients described below.

## 已核验的内容

- 从 [Left to Solve 题面文件](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a245046.lean) 逐字取出解集定义，在 `Audit.lean` 中用反身性核对。没有引用平台中留空的 main 定理。
- 证明 Cassini 和 Catalan 恒等式、任意固定偶数间距下的有限性及显式界。若 $j=i+2h$，$k$ 为非斐波那契数，$k^2+B=F_iF_j$，则 $k\le B+F_h^2$。这一结论不依赖两个估计。
- 在任意特征零域上，验证环面内清分母方程的梯度不同时为零（第 508 行）以及边界根为单根。这两项局部计算尚未连接到代数几何库的正规交叉定义。
- 证明 Binet 乘积公式、对数不等式到例外多项式的归约、多项式零点落在有限条直线上、直线按剩余类拆成等差下标的证明。对于最后一步，先对 $(i,j-i)$ 用良拟序，再取第二下标模 $2s$ 的剩余类，保证方向保持奇偶。
- 沿等差下标代入多项式，分解为平方与无平方因子两部分。证明固定小下标时三项式不能为平方，两下标增速不同时代数整数的单位系数阻碍平方，增速相同时常数项的符号强制间距为偶数。
- 结论的量词为对每个 $n\ge1$，合格的 $k$ 构成有限集。未形式化让 $n$ 也变化的更强猜想。

## 缺少的两项证明

取 $x=(1+\sqrt5)/2$，$B=F_n^2$。

1. **SurfaceEstimate**（第 558 行）。对 Binet 方程上的点，在某个非零二元多项式的零点集之外，证明
   $$
   \tfrac34(i+j)\log x\le\log k+C.
   $$
   纸面论证在 $\mathbb P^1\times\mathbb P^1$ 上应用截断 Vojta 不等式。还需把代数曲线和边界构造成 Lean 的正规交叉除子，建立其对数典范高度与有限处计数，并取得例外多项式。
2. **CurveEstimate**（第 631 行）。若 $Q$ 是非常数无平方因子多项式且 $Q(0)\ne0$，固定实数 $c>0$、多项式 $U$ 和整数 $m\ge0$，则
   $$
   U(x^t)^2 Q(x^t)=c(x^t)^m k^2,\qquad k\in\mathbb N_{>0}
   $$
   中的 $t$ 有界。形式化接口允许实系数。若存在无穷多个不同的 $t$，在足够多的 $x^t$ 处插值可知 $U^2Q/c$ 的系数属于 $\mathbb Q(\sqrt5)$。在该数域中重新提取平方因子，剩余多项式仍非常数，因为 $Q$ 有奇重数根。此后可按英文稿第 2 节在射影直线上使用截断 Vojta 不等式。插值、数域处理和这次高度估计尚未在 Lean 中接通。

[OpenAI 第 383 组定理](https://github.com/openai/math/blob/main/lean/docs/383.md)及 [MIT 核验记录](https://math.mit.edu/~drew/vojta/)提供了上游定理的资料。该定理是一般代数几何形式，不能直接充当上面任一命题的证明。[平台检查规则](https://lefttosolve.com/join.txt)只允许在指定导入后追加 Mathlib 导入。平台提交还需满足其文件格式和版本限制。

## 复核方法

本次使用 Lean 4.34.1，Mathlib 提交 `d13f23b723b8a846827a245b89c10fc7d3f11612`。A245046.lean 只导入 Mathlib 模块。Audit.lean 单独导入 A245046 并核对定义、打印定理类型和公理清单。若已配置相同版本的 Mathlib 工程，将两个文件放在工程根目录后，可在 PowerShell 运行以下命令。

```powershell
lake env lean -j2 -s65536 -o A245046.olean A245046.lean
lake env powershell -NoProfile -Command '$env:LEAN_PATH = (Get-Location).Path + [IO.Path]::PathSeparator + $env:LEAN_PATH; lean -j2 -s65536 Audit.lean'
```

本地实测使用直接指定 LEAN_PATH 的 lean.exe。核对第 1113 行的 `conditional_main` 类型时，应逐一查看 `hc` 和 `he`。第 1071 行为题面解集定义。

A245046.lean 的 SHA-256 为 `BE3A8B82F29D59D9E2D87495BA4E5A5FC2683BF48F0EDDD208D3CC04EB175B45`。


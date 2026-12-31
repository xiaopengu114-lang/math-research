# MO 236296 · A uniform first absolute moment bound for a switching random walk

**Update · [Lean v4](lean-v4/)** · [Full source archive](https://github.com/xiaopengu114-lang/math-research/releases/download/mo-236296-lean-v4/MO236296-Lean-Kernel-v4.zip). The new coefficient is 0.998716. The text below documents the original v1 release.

**Computer-assisted proof candidate · 26 December 2026 · v1**  
[English manuscript](MO236296-en.pdf) · [中文论文](MO236296-zh.pdf) · [Run the checks](REPRODUCE.md) · [Prior work](PRIOR-WORK.md) · [中文说明](#中文说明)

We address the explicit inequality in [Kasper's MathOverflow question](https://mathoverflow.net/questions/236296/self-adjusting-random-walk). Start at $Z_0=0$. At each date draw a fresh increment. Use the fixed law $A$ when the current position is nonnegative, including zero, and the fixed law $B$ when it is negative. Suppose $\mathbb E A=-\alpha$, $\mathbb E B=\alpha$, $\alpha>0$, and both variances are at most $\sigma^2$. The proposed theorem is

$$
\mathbb E|Z_n|\le \alpha+\frac{999}{1000}\frac{\sigma^2}{\alpha}
\qquad\text{for every integer }n\ge0 .
$$

There is no restriction to symmetric, bounded, lattice or inward-only steps. The estimate would imply the [formal mathematical target](https://github.com/lefttosolve2/open-math-agents/blob/ba525e0674769efc24d11d76bca714ddc3a459b0/statements/mo-236296.lean) at equal variances. The coefficient is a certified threshold in the proposed argument. Its optimality remains open.

## How to check the argument

Read either manuscript, then run both finite checks. From the directory containing this file use Python 3.10 or newer with assertions enabled.

    python -B verify.py --workers 4

The default proof checks require only the Python standard library. The [reproduction guide](REPRODUCE.md) explains the parameters, independent diagnostics and dependencies. A passing run establishes the finite claims subject to the verifier implementations. The analytical reduction needs separate mathematical review.

| Range of $s=\sigma^2/\alpha^2$ | Mathematical reduction | Exact check |
| --- | --- | --- |
| $0 < s \le 3/2$ | One-sided running maxima, last two transitions and a polytope of feasible moments | 20,040 profiles and 59,259 final rectangles. Coefficient at most 0.9899959 |
| $s\ge3/2$ | A quartic potential, random holding times and inequalities for the two fixed laws | 150 families, 561 vertices, 986 full triangles. Ratio to $\alpha(1+s)$ at most 0.998921154 |

At $s=0$ the distance alternates between 0 and $\alpha$. The ranges overlap at $3/2$. Neither the derivation nor the checks replace the step distributions by a finite set of test laws.

## Files and review status

* [English TeX](MO236296-en.tex) and [中文 TeX](MO236296-zh.tex) are standalone sources.
* [Certificate](certificate/) contains the two principal verifiers, integer coefficient files, triangulations and optional accelerated checks.
* The separate [analytical review](audit/ANALYTIC-AUDIT.md) and [中文摘要](audit/ANALYTIC-AUDIT.zh.md) describe internal AI checks and their limits. Additional computations are in [review/](review/).
* [Public references and credits](PRIOR-WORK.md) include the work of mariebks and other earlier contributors on the [Left to Solve desk](https://lefttosolve.com/p/mo-236296). See also [source identifiers](sources.json) and [SHA-256 file hashes](SHA256SUMS.txt).

Project account **xiaopengu114-lang**. OpenAI Codex assisted the analysis, computation, writing and internal review. The release has no human peer review, Lean kernel proof, or Left to Solve acceptance or points. No claim to priority is made. The problem and earlier mathematical methods are credited separately. Review of the continuum reduction and the integer verifiers is welcome.

## 中文说明

[中文论文](MO236296-zh.pdf)针对原帖的逐时一阶矩猜想。原帖的 $X_t$ 对应文中的 $Z_{t-1}$。在两侧固定分布、每步独立新取样、向内均值大小为正数 $\alpha$、方差各自不超过 $\sigma^2$ 的条件下，稿件给出的上界为 $\alpha+0.999\sigma^2/\alpha$。允许向外跳、跨越零点、零步与无界支撑。

请结合论文和[复算说明](REPRODUCE.md)核查。主要复算只需 Python 标准库，不依赖外部优化器。低方差部分核验七段，高方差部分核验五段并包含各三角形内部的二次修正。摘要值用于辨别文件变化。全量计算的作用是核验有限数学命题，连续归约仍需人工审阅。

本稿属于 AI 辅助的计算机证明候选。尚未通过人类同行评审、Lean 内核检验或平台验收，未据此计分，也不作首创性认定。先行工作和检索局限见[来源说明](PRIOR-WORK.md)。

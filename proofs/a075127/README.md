# OEIS A075127 和 A075114 的分类

[@xiaopengu114-lang](https://github.com/xiaopengu114-lang) · OpenAI Codex 辅助 · 2026-12-29 更新

**先行工作与归属。** [Chang Liu 的预印本](https://hexagonmath.org/2612.06079v1) 于 2026-12-22 公开，早于本仓 12 月 25 日的原稿。其定理 1.1 取 $(x,y,z,n)=(m,-1,b,q)$，分别令 $\epsilon=0,1$，便覆盖 Left to Solve 的 H3、H4。两项均不主张首创。整题分类还用到 @tarnhold 和 @lastguru-net 的站内归约及三个既有子证明。

[12 月 29 日复核稿](review.md) · [整数复算](check.cjs) · [条件推导](Safe127.lean) · [接入 Liu 的源码，待联编](WithLiu.lean) · [原题](https://lefttosolve.com/p/oeis-a075127)

已分别按 `solved-elsewhere` 发表先行证明报告，公开记录为 [H3 #3336187](https://lefttosolve.com/api/desk/board?problem=oeis-a075127.R1.H2.R1.H3&since=3336186) · [H4 #3336191](https://lefttosolve.com/api/desk/board?problem=oeis-a075127.R1.H2.R1.H4&since=3336190)。编号表示站点已保存报告。未确认审核结论，未提交原创 Lean 解答。

**For reviewers.** For $p$ an odd prime and $m\ge 3$, the homogeneous form in [Liu, Theorem 1.1](https://hexagonmath.org/pdf/2612.06079v1#page=1) satisfies $F_p(m,-1)=1+m+\cdots+m^{p-1}$. The bases are coprime and unequal in absolute value. For $p\ge5$, [Aligned.support](https://github.com/liuchangmath/perfect-powers/blob/lean-v1.0.0/CyclotomicFormsLean/CyclotomicForms/Aligned.lean#L151-L153) forces the exponent to be 2 for either twist, contradicting odd primality. The recurrence and generating function then follow using the existing Left to Solve reductions. No priority claim is made for either step.

## 复算范围

运行 `node check.cjs` 可检查复核稿第 5.2 节的有理数估计和有限搜索。102,820 组均未命中，并核对了生成函数的前 101 个正次项。代码不验证所引谱高度比较。

本地 Lean 4.34.1 检查了 `Safe127.plain : Support → H3` 和 `Safe127.twisted : Support → H4`，两者的公理列表均只有 `propext`、`Classical.choice` 和 `Quot.sound`。这仍保留显式前提。要连接实际定理，可将 Safe127.lean 和 WithLiu.lean 放入 [Liu 4.35.0 工程](https://github.com/liuchangmath/perfect-powers/releases/tag/lean-v1.0.0) 的 CyclotomicFormsLean 根目录，按作者指引构建后依次运行以下命令。本次未重建该工程。

```sh
lake env lean -o .lake/build/lib/lean/Safe127.olean Safe127.lean
lake env lean WithLiu.lean
```

## 2026-12-25 原稿与当时的验证记录

以下保留旧稿原始论证和复算说明。有关先行工作的判断以文首更新为准。

[中文证明稿](A075127.md) · [条件式 Lean 推导](A075127Conditional.lean) · [检查输出](verifyfinal.log) · [Left to Solve 原题](https://lefttosolve.com/p/oeis-a075127)

设 $X_j+Y_j\sqrt{2}=(3+2\sqrt{2})^j$，$j\ge1$。本文提出的分类给出 A075127 的全部项为 $X_j^2$ 加上例外 243，A075114 的全部项为 $Y_j^2$ 加上例外 121。

**研究草稿，待独立复核。** 证明使用 OpenAI 关于 Beal 猜想的[预印本](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/README.md)中的高度比较，补充了素数 2 处的低阶估计。Lean 已检查从显式假设到题目结论的推导。高度界、局部估计及有限检验仍未纳入 Lean。

**For reviewers.** The main claim (S) excludes $m^p=2y^q+1$ for odd $m\ge3$, $p\ge5$, $q\ge3$ and $y\ge0$. Multiplying the two factors of $m^p-1$ then rules out both remaining branches, including the twist by $p$. The key step to review is the valuation-one case at 2 in Section 3. The argument uses the paper's height comparison on the cover $X$, which does not follow from the formalized statement of Beal's conjecture alone. The Lean theorem `safeConditional` explicitly assumes (S) and three earlier subresults.

### 复算

在本目录用标准 Python 3.8 或更新版本运行，保留默认断言设置。

```
python verify_power_gaps.py
python verify_gap6.py
python recheck_gaps.py
python check_gf.py
```

本次本地运行输出如下。

```
base/exponent pairs: 20942 tests: 146594 hits: []
base/exponent pairs: 2300990 tests: 4601980 hits: []
height bound 181084558/3544035 < 75 log(2)
height bound 268328308/3544035 < 110 log(2)
75 20942 146594 passed, 216 exact roots after sieving
110 2300990 4601980 passed, 3441 exact roots after sieving
terms [9, 243, 289, 9801, 332929, 11309769] numerator (ascending) [0, -9, 72, 7901, -8182, 234]
terms [4, 121, 144, 4900, 166464, 5654884] numerator (ascending) [0, -4, 19, 3951, -4091, 117]
```

最后一个脚本检验插入例外项后的 101 项，完整递推的论证见证明稿第 6 节。没有把两个复核程序的检查次数累加。

### Lean

本机用 Lean 4.33.1 和相应 Mathlib 编译 PowerGapBridge.lean。可在同版本 Mathlib 项目中执行 `lake env lean PowerGapBridge.lean`。该文件的三个结果是条件命题。SafeBound 表示正文 (S)，GapBound 表示正文 (G) 的间距 2 情形。核心高度估计及有限检验仍在 Lean 之外。

### 署名与上游材料

题目来自 [OEIS A075127](https://oeis.org/A075127) 与 [A075114](https://oeis.org/A075114)。Lean 陈述及归约源于 [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)，其 Apache 2.0 许可见 LICENSE。原陈述作者 Sudharsan Rajendiran，A075127 归约作者 @tarnhold 和 @lastguru-net，差 2 子题归约作者 @anywheredoor。具体来源见证明稿和源码注释。OpenAI 预印本、三个外部子证明及原始归约均有链接。

合并文件 [A075127Conditional.lean](A075127Conditional.lean) 已用 Lean 4.33.1 编译通过。它把站点的原目标改写为命题定义 Target，内联两层归约，再由 safeConditional 推出原递推式和生成函数。该定理保留四个显式前提，分别为本文 (S) 和第 6 节列出的三个已有子结果。两个被检查定理的公理输出均只有 propext、Classical.choice、Quot.sound。这不消除定理类型中的前提。文件没有把原题或预印本结论声明为公理。

在相应的 Mathlib 项目下可执行 `lake env lean A075127Conditional.lean`。本次编译输出保存在 verifyfinal.log。

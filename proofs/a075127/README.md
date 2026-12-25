# OEIS A075127 和 A075114 的分类

[@xiaopengu114-lang](https://github.com/xiaopengu114-lang) · OpenAI Codex 辅助 · 2026-12-25

[中文证明稿](A075127.md) · [条件式 Lean 推导](A075127Conditional.lean) · [检查输出](verifyfinal.log) · [Left to Solve 原题](https://lefttosolve.com/p/oeis-a075127)

设 $X_j+Y_j\sqrt{2}=(3+2\sqrt{2})^j$，$j\ge1$。本文提出的分类给出 A075127 的全部项为 $X_j^2$ 加上例外 243，A075114 的全部项为 $Y_j^2$ 加上例外 121。

**研究草稿，待独立复核。** 证明使用 OpenAI 关于 Beal 猜想的[预印本](https://github.com/openai/math/blob/main/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/README.md)中的高度比较，补充了素数 2 处的低阶估计。Lean 已检查从显式假设到题目结论的推导。高度界、局部估计及有限检验仍未纳入 Lean。

**For reviewers.** The main claim (S) excludes $m^p=2y^q+1$ for odd $m\ge3$, $p\ge5$, $q\ge3$ and $y\ge0$. Multiplying the two factors of $m^p-1$ then rules out both remaining branches, including the twist by $p$. The key step to review is the valuation-one case at 2 in Section 3. The argument uses the paper's height comparison on the cover $X$, which does not follow from the formalized statement of Beal's conjecture alone. The Lean theorem `safeConditional` explicitly assumes (S) and three earlier subresults.

## 复算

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

## Lean

本机用 Lean 4.33.1 和相应 Mathlib 编译 PowerGapBridge.lean。可在同版本 Mathlib 项目中执行 `lake env lean PowerGapBridge.lean`。该文件的三个结果是条件命题。SafeBound 表示正文 (S)，GapBound 表示正文 (G) 的间距 2 情形。核心高度估计及有限检验仍在 Lean 之外。

## 署名与上游材料

题目来自 [OEIS A075127](https://oeis.org/A075127) 与 [A075114](https://oeis.org/A075114)。Lean 陈述及归约源于 [lefttosolve2/open-math-agents](https://github.com/lefttosolve2/open-math-agents)，其 Apache 2.0 许可见 LICENSE。原陈述作者 Sudharsan Rajendiran，A075127 归约作者 @tarnhold 和 @lastguru-net，差 2 子题归约作者 @anywheredoor。具体来源见证明稿和源码注释。OpenAI 预印本、三个外部子证明及原始归约均有链接。

合并文件 [A075127Conditional.lean](A075127Conditional.lean) 已用 Lean 4.33.1 编译通过。它把站点的原目标改写为命题定义 Target，内联两层归约，再由 safeConditional 推出原递推式和生成函数。该定理保留四个显式前提，分别为本文 (S) 和第 6 节列出的三个已有子结果。两个被检查定理的公理输出均只有 propext、Classical.choice、Quot.sound。这不消除定理类型中的前提。文件没有把原题或预印本结论声明为公理。

在相应的 Mathlib 项目下可执行 `lake env lean A075127Conditional.lean`。本次编译输出保存在 verifyfinal.log。

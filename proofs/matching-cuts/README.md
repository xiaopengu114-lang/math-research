# Rank budgets for transversal cuts of a matching

**Zhihe Wang** · [Hexagon 2612.07775, v1](https://hexagonmath.org/2612.07775) · 2026-12-25 · math.CO · MSC 15A69

[Read the paper](paper/matching-cuts.pdf) · [TeX source](paper/main.tex) · [Original source ZIP](paper/Hexagon-review-pdfLaTeX.zip) · [Lean and numerical checks](verification/) · [SHA-256](SHA256SUMS)

## 三种切分需要多大的秩？

把三对变量各自相等的指示函数相乘。每一对变量都要分到矩阵的行、列两侧。忽略整体转置，共有四种切分。若只允许三种，且每项只能在指定切分上使用有限秩，所需的最小公共秩指数是多少？

稿件给出的答案是 **2**。每对变量各取 $d$ 个值时，最小公共宽度为 $d^{2+o(1)}$。这个渐近结论没有断言有限维时宽度恰为 $d^2$。

- **下界**用三条互成 120° 的单位向量同时阻止三个指数低于 2 的切分。这个方向构造已有[先行工作](https://github.com/earthking11/aimath/blob/main/paper/elliptope_crossing.tex#L149-L167)。
- **上界**把前两对拆成指数 $1$ 和 $\sqrt{3}$ 的两项。第一项直接乘上第三对，第二项再做一次均衡交叉分解，最终三个指数均为 2。所用的[两切分定理](https://arxiv.org/pdf/2612.31998v1#page=6)和几何下界是外部输入。
- **进一步的结果**包括匹配对的数量固定时的平方平均充分条件、权重为 $(p,p,q)$ 且预算为 $(a,b,r,r)$ 的边界、受限切分族的乘积公式，以及调和谱的四条保真度曲线。

## Verification and provenance

[Hexagon](https://hexagonmath.org/about) hosts the public preprint under [HEX 1.0](https://hexagonmath.org/licenses/nonexclusive-distrib/1.0/). Repository moderation does not assess mathematical correctness or novelty. The submission disclosed primarily AI-generated text and no human verification or understanding of any part at submission time.

Zhihe Wang proposed the general research direction. OpenAI Codex formulated the specific problems, developed the arguments, searched the literature, drafted the manuscript and wrote the formal and numerical checks. The Lean proofs cover selected statements. In particular, the main rank theorem assumes the two-cut upper bound and the simultaneous direction obstruction. See the [theorem map](verification/README.md#map-from-the-draft-to-the-source) for the precise scope.

| What to inspect | Files |
| --- | --- |
| Three-pair rank region and substitutions | [Tradeoff](verification/Tradeoff.lean) · [Geometry check](verification/GeometryCheck.lean) |
| Product and mean-square constructions | [Fusion](verification/Fusion.lean) · [MeanSquare](verification/MeanSquare.lean) |
| Weighted threshold and error inequalities | [Consequences](verification/Consequences.lean) |
| Reproducible checks | [Instructions](verification/) · [Lean output](verification/logs/lean.txt) · [Numerical output](verification/logs/numerical.txt) |

## Build the paper

The PDF in this directory tree was built locally from the submitted source. The ZIP preserves the original three files byte for byte. From this project directory, run the following commands with pdfLaTeX.

```sh
cd paper
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

The verification files are separate from the Hexagon source package. To verify the file hashes in a checkout that preserves line endings, run `sha256sum -c SHA256SUMS` in this directory.

# Papers and research manuscripts / 论文与研究稿索引

[返回数学成果总索引](../README.md) · 2027-01-02 (UTC+8)

本页按可独立阅读、可复查的数学贡献整理公开材料，而非按 Left to Solve 积分排名。GitHub 研究稿、预印本服务器公开记录、Lean 本地检查、平台验收和同行评审是不同状态；不宣称全球首创。尚未公开的候选稿不在本页列出。

## Already available as preprints / 已公开的预印本

| Work | Contribution | Status and source |
| --- | --- | --- |
| Matching-cut rank budgets | 三对变量、三种切分的公共秩指数 2；相关乘积和加权推广。 | [Hexagon 2612.07775](https://hexagonmath.org/2612.07775) · [PDF、源码与条件核验](../proofs/matching-cuts/)。独立输入及形式化范围见证明目录。 |
| MO420694 · Dyadic occupancy records | 迭代对数级的占用最大值、纪录与频率关系、首次六重的证书。 | [GitHub 预印本 v1](../proofs/mo-420694/paper/MO-420694-preprint.pdf) · [复核及数据](../proofs/mo-420694/)。原母题的无界性已有他人证明；本文加强结论未作首证认定，定量部分尚待独立审查。 |

## Manuscripts with scope for standalone papers / 值得整理论文的公开成果

| Work | Specific contribution and scope | Evidence and review needed |
| --- | --- | --- |
| MO236296 · Switching random walks | 任意时刻一阶绝对矩上界，允许无界增量及两侧不等方差；v4 系数 0.998716，最优系数仍未知。 | [v1 双语论文](../proofs/mo-236296/) · [v4 完整 Lean 工程](../proofs/mo-236296/lean-v4/)。整理统一的英文 v4 稿，独立重放并审核先行方法的归属；平台核验与同行评审未完成。 |
| MO314229 · Tiling squares with oblongs | 连续矩形的存在性已验收；构造区间及充分大 N 的模 4 分类是更强的论文方向。 | [验收与构造](../proofs/mo-314229/) · [公开渐近笔记](https://lefttosolve.com/api/desk/board?problem=mo-314229&since=2542958)。需把覆盖全部充分大 N 的推导和可读构造写成完整论文；渐近分类不是已验收的 Lean 定理。 |
| MO311485 · Transcendence of reciprocal polynomial sums | 双边和的超越性、反射对称的一侧结果、带两符号的平方自由参数联合代数独立族。 | [英文论文](../proofs/mo-311485/v2/paper.pdf) · [定理、外部 Schanuel 输入与复验](../proofs/mo-311485/v2/)。一般单边猜想未解，论文应聚焦已证明定理，注明外部重大定理与独立核验。 |
| MO224351 · Weighted Simsun sums | 显式有限和，精确首项与修正项，根极限 8/e³，渐近比值为 1 的上界。 | [研究稿、先行粗界与复算](../notes/mo-224351/)。分析证明须独立复核；有限数值核对不是渐近证明。 |
| A309027 · Perfect powers of a quadratic | 无界指数的素数幂分类；任意整数底数的加强稿提供循环高度与经典对数两条路线。 | [双语论文与 Lean](../proofs/a309027/)。母题 Lean 本地通过；任意合数底数加强版未完全形式化，经典路线须核验对数界和完整筛证。 |
| MO450771 · A triangular variant of Brocard's problem | n!+1 的三角数分类；多边形数范围的独立推广。 | [完整母题 Lean、精确证书及先行工作](../proofs/mo-450771/)。多边形推广另行纸面审阅，并将 Tariolle、Hotta 与 OpenAI 的关键输入明确归属。 |
| MSE3202090 · Prime-power differences | 奇素数幂差重复分类，及素数幂底数的推广。 | [论文与完整 Lean 发布包](https://github.com/xiaopengu114-lang/math-research/releases/tag/mse-3202090-v1)。依赖新高度不等式；需审阅推广和既有文献的边界。 |
| A356856-c2 · Least primitive root density | 相对素数密度存在及区间 0.5480644 < δ < 0.5484495，明确 ERH 输入。 | [证明稿与算术证书](../notes/oeis-a356856-c2/)。局部 Lean 已查，解析与联合密度连接未全形式化；注明 ERH 的外部核验而非本地重放。 |
| A379817 · Stirling identities and extensions | 任意前缀公式、缺失初值、参数推广、分母及 Smith 型。 | [证明与整数核验](../notes/a379817/)。前三式为经典已知推论，不作首创主张；聚焦新增推广。 |
| A245046 · Fixed-index finiteness | 固定 Fibonacci 下标时非 Fibonacci 解集有限，不断言下标集合有限。 | [v2 完整 Lean、证明与日志](../proofs/a245046/)。外部审核待定，引用截断 Vojta 定理；可作为方法相关数论短稿。 |
| A225106 · Prime-power sums | 素数幂集合中可表为两不同成员之和的项有限。 | [证明与核验包](../proofs/a225106/)。既有 abc 归约须充分引用；可独立发表其闭合估计或合并为有明确共同方法的数论研究稿。 |

## Scope and release checklist / 范围与发布核对

- 原题、主要定理、先行文献和作者贡献准确标注；已知结论与新增定理分开。
- 文稿结论与正式检查声明逐项对照，注明外部定理及尚未形式化的步骤；不将局部检查称作整篇证书。
- 保留可复现源码、环境版本、独立复核报告和校验值；AI 参与方式透明记录，预印本公开并不等于同行评审。
- 原始公开链接及历史版本不移动；已有他人先行完整证明的贡献见[归档索引](../prior-art/archived-contributions.md)。

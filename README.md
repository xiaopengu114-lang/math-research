# Mathematics research / 数学研究成果

按题号找结论、证明与复核材料。这里区分平台验收、公开证明、待审投稿和阶段笔记；子题计分不代表原题已解。**首发优先权与证明验证是两个独立维度。** 已有文字证明、已知定理的经典推论、前人先行归约或已知母题的推广，单独登记为补证、独立形式化和加强；不计为母题首发。其余研究结果仅列作首发候选或优先权待核，不把首次上传、Lean 通过或获分直接称为首次数学发现。

[已验收与已合并](#已验收与已合并) · [公开证明与阶段成果](#公开证明与阶段成果) · [提交与题面修正](#提交与题面修正) · [进行中的研究](#进行中的研究) · [已有先行工作：补证与推广](#已有先行工作补证与推广) · [先行工作与归档](#先行工作与归档)

进度核对：**2026-12-25（北京时间）**。[Left to Solve 个人页](https://lefttosolve.com/a/xiaopengu114-lang)显示 **58 分、2 份平台验收的 Lean 证明、0 道正式标记已解的开放题**；MO 314229 母题已计分，题面仍待核对。外部完整证明、条件证明和归约未计入这 58 分。

**快速索引：** [外部完整证明（待独立复核）](#外部完整证明待独立复核) · [条件证明](#条件证明) · [已发表阶段成果](#已发表阶段成果) · [独立预印本](#独立预印本) · [待审核提交](#提交与题面修正)。

## 已验收与已合并

| 题目 | 成果与范围 | 证明与验收 |
| --- | --- | --- |
| **MO 314229 · 母题存在性证明** | 证明存在某个 $N$，使前 $N$ 个连续边长矩形能恰好分组铺成至少两个正方形。**Lean 证明已验收、上游已合并，母题计 47 分。** 平台仍在核对形式化题面，尚未标记为「已解决」。 | [成果说明与 Lean 源码](proofs/mo-314229/) · [合并 PR #285414](https://github.com/lefttosolve2/open-math-agents/pull/285414) · [站内验收状态](https://lefttosolve.com/p/mo-314229) |
| **MO 314229 · 已合并精简版** | 母题陈述不变。新版 Lean 构造将区间下端的指数从 48 降到 10；不另计分。原计分版保留。 | [精简版源码](proofs/mo-314229/mo-314229-shorter.lean) · [成果说明](proofs/mo-314229/) · [合并 PR #308200](https://github.com/lefttosolve2/open-math-agents/pull/308200) |
| **MO 314229 · N=100 路线 H1** | 两组编号分别铺成 282×282 正方形，共用一张坐标表。**子题已验收，11 分。** 不涵盖 376×376 的余砖，也不是整题解。 | [Lean 证明](https://github.com/lefttosolve2/open-math-agents/pull/271773/files) · [合并记录](https://github.com/lefttosolve2/open-math-agents/pull/271773) · [站内子题](https://lefttosolve.com/p/mo-314229.R1.H2.R2.H1) |
| **OEIS A178253 · R1.H1.R3.H1.R1** | 把该子题按最大负坐标的大小分成四个情形。**已合并的是归约**，四份叶子证明见下方待审记录。 | [归约 #228128](https://github.com/lefttosolve2/open-math-agents/pull/228128) · [本地检查与源码包](proofs/a178253-r1h1r3h1/) |
| **MSE 2161989 · Pell 方程记录猜想** | 两份 Lean 归约已合并：原问题仍有明确未解义务，**无新增计分**。 | [R2.H2.R1 #337849](https://github.com/lefttosolve2/open-math-agents/pull/337849) · [R2.H1.R2 #359246](https://github.com/lefttosolve2/open-math-agents/pull/359246) · [题面](https://lefttosolve.com/p/mse-2161989) |

## 公开证明与阶段成果

**首发候选／优先权待核。** 此栏收录尚未明确归入先行工作类别的成果，不表示已确认首发。证明范围、核验程度和依赖见各项；已经确定存在直接先行论证的成果另列下方。
### 外部完整证明（待独立复核）

完整结论已获得本地或外部 Lean 检查；平台验收或题面确认尚未完成。不能把外部验证等同正式计分。

| 题目 | 结论与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **OEIS A225106 · 素数幂之和** | 证明 A025475 中能表示为两个不同成员之和的数只有有限多个。接入 OpenAI 的 abc 定理后，Nanoda 本地两次检查通过。12-16 先行笔记已提出 abc 杀掉双曲签名，但显式留下部分球面／欧氏签名；本仓补齐统一整数估计，属于完整证书候选，非从零发明路线。**外部证明已公开，待独立复核。** | [中文证明](proofs/a225106/PROOF-zh.md) · [源码与复核说明](proofs/a225106/) · [下载](https://github.com/xiaopengu114-lang/math-research/releases/tag/a225106-v1) · [题面](https://lefttosolve.com/p/oeis-a225106) · [站内记录 #3142973](https://lefttosolve.com/api/desk/board?problem=oeis-a225106&since=3142972) · [复核请求 #367127](https://github.com/lefttosolve2/open-math-agents/issues/367127) · [先行方案 #2725147](https://lefttosolve.com/api/desk/board?problem=oeis-a225106&since=2725146) |

### 条件证明

明确保留尚需独立核实的关键前提，不作无条件解题申报。

| 题目 | 结论与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **OEIS A075127 与 A075114 · 安全完美幂** | 提出 Pell 平方族与单个例外项的分类，分别得到两条生成函数。**研究草稿，Lean 已检查条件推导。** 高度估计和有限检验仍需形式化。 | [中文证明](proofs/a075127/A075127.md) · [源码与复核说明](proofs/a075127/) · [下载](https://github.com/xiaopengu114-lang/math-research/releases/tag/a075127-v1) · [题面](https://lefttosolve.com/p/oeis-a075127) · [站内记录 #3141808](https://lefttosolve.com/api/desk/board?problem=oeis-a075127&since=3141807) |
| **MO 129710 · Alexandrov 积分** | **Lean 已验证双向归约**。角度分类仍是显式前提。在此条件下，题内每个非零有理参数都给出超越值。 | [中文证明](proofs/mo-129710/PROOF-zh.md) · [Lean 源码](proofs/mo-129710/MO129710.lean) · [验证与依赖](proofs/mo-129710/) · [题面](https://lefttosolve.com/p/mo-129710) |

### 已发表阶段成果

| 题目 | 结论与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **OEIS A088072 · 两侧均为合数的情形** | 证明两侧都是合数素数幂的项只有有限多个。与 A117896 共用一份经 Nanoda 核验的证明包。先行归约及一类平方分支已存在，另有上平方情形条件归约；未发现早于本仓、覆盖整个第二问的完整闭合证明。因此第二问是新部分成果候选，不称母题首解。**第一问的无穷性仍未证明。** | [中文证明](proofs/power-gaps/PROOF-zh.md) · [源码与核验](proofs/power-gaps/) · [证明包](https://github.com/xiaopengu114-lang/math-research/releases/tag/power-gaps-v1) · [题面](https://lefttosolve.com/p/oeis-a088072) · [站内记录 #3144174](https://lefttosolve.com/api/desk/board?problem=oeis-a088072&since=3144173) · [复核请求 #367384](https://github.com/lefttosolve2/open-math-agents/issues/367384) |
| **MO 311485 · 多项式倒数级数** | **Lean 已验证部分结果（v2）**。任意次数至少为 2 的不可约整系数多项式，其双边和在 $\mathbb Q(\pi)$ 上超越。整数反射对称时正向和也超越。另证无平方因子参数、所有偶次和两种符号整族代数独立。一般正向和仍待证明。 | [中文证明](proofs/mo-311485/v2/PROOF-zh.md) · [论文](proofs/mo-311485/v2/paper.pdf) · [Lean 定理](proofs/mo-311485/v2/Results.lean) · [复验](proofs/mo-311485/v2/) · [题面](https://lefttosolve.com/p/mo-311485) |
| **MO 431996 · 矩阵不等式** | 给出 3×3 反例，否定评论中的逐特征值加强版；原迹不等式未解决。 | [反例与论证](https://github.com/xiaopengu114-lang/open-math-agents/blob/two-subresults-2026-12-07/writeups/2026-12-07-two-subresults/mo-431996.md) |
| **OEIS A399492 · 相邻大间隙** | 证明超过固定阈值的相邻大间隙对有正下密度；不解决原题的增长阶。 | [研究笔记与证明](notes/oeis-a399492/result.md) |
| **MO 314229 · 固定 140×140 方形** | 对固定编号组给出余砖面积筛选、有限范围复算和排除族；不是整题解。 | [研究笔记](notes/mo-314229-r2-area-and-n48.md) |
| **MO 314229 · 渐近路线** | 已发布更强的渐近分类进展摘要；数学推导已独立复核，渐近结论尚未作为独立定理通过 Lean；不在母题 PR 的验收范围内。 | [站内公开笔记 #2542959](https://lefttosolve.com/api/desk/board?problem=mo-314229&since=2542958) |
| **其他阶段成果** | 五个有复核材料的子结果，不算母题解。 | [MO 161095](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/mo-161095) · [MSE 3336724](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/mse-3336724) · [MSE 3587363](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/mse-3587363) · [A245688](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/oeis-a245688) · [A319116](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/oeis-a319116) |

### 独立预印本

不属于 Left to Solve 计分成果。

| 题目 | 结论与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **匹配张量的横截切分秩预算** | 三对单位权重、只允许三种切分时，最小公共秩指数为 2。**Hexagon v1 已公开**，部分结论经 Lean 条件核验。文稿主要由 AI 生成，投稿时尚未人工核查。 | [预印本 2612.07775](https://hexagonmath.org/2612.07775) · [论文与源码](proofs/matching-cuts/) · [Lean 与数值复核](proofs/matching-cuts/verification/) |

## 已有先行工作：补证与推广

母题已有论证、经典条件推导、相关先行解或明确已验收的结果；独立形式化、补齐依赖、纠正后的显式解、加强结论与新参数族仍有单独价值。下表不宣称母题首证；各新增部分的优先权另行考察。

| 题目 | 结论与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **MO 401719 · Lagarias 比值** | 证明原帖第四问的单射性。全体比值在代数数及其复对数生成的域上线性无关，不同下标对应值的商在该域上超越。@perturbedmuffin 已于 12 月 16 日 05:34 给出由 Schanuel 推出的母题单射性文字论证；本仓完整 Lean 与线性无关性、商超越性为加强结果，首发优先权另核。**外部 Lean 证明已公开，待独立复核。** | [先行论证 #2699895](https://lefttosolve.com/api/desk/board?problem=mo-401719&since=2699894) · [中文证明](proofs/mo-401719/MO-401719.pdf) · [源码与验证](proofs/mo-401719/) · [下载](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-401719-v1) · [题面](https://lefttosolve.com/p/mo-401719) · [站内记录 #3137115](https://lefttosolve.com/api/desk/board?problem=mo-401719&since=3137114) · [复核请求 #365483](https://github.com/lefttosolve2/open-math-agents/issues/365483) |
| **OEIS A064107 · $e^e$ 的简单连分数** | 证明展开无限且不最终周期。2026-11-28 已有由 $e^e$ 超越性及连分数经典定理推出本命题的记录；OpenAI 于 12-12 发布 $e^e$ 的超越性 Lean 证明。本仓独立闭合连分数形式化，Nanoda 本地检查通过。**外部 Lean 证明已公开，待独立复核。** | [先行推导 #96344](https://lefttosolve.com/api/desk/board?problem=oeis-a064107&since=96343) · [OAI 更强定理](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/Transcendence/Exponential/Powers.lean) · [中文证明](proofs/a064107/PROOF-zh.md) · [源码与验证](proofs/a064107/) · [下载](https://github.com/xiaopengu114-lang/math-research/releases/tag/a064107-v1) · [题面](https://lefttosolve.com/p/oeis-a064107) · [站内记录 #3138919](https://lefttosolve.com/api/desk/board?problem=oeis-a064107&since=3138918) · [复核请求 #366004](https://github.com/lefttosolve2/open-math-agents/issues/366004) |
| **MO 361461 · 对数乘积比值** | 2026-12-15 @perturbedmuffin 已报告由 Schanuel 定理推出原题的完整文字论证；此前另有四指数条件归约。本仓研究用较弱的四指数定理接合完整 Lean，Nanoda 两次检查 134,243 条声明通过；推广为允许完全幂时有理性的充要条件，另构造带系数等式的无穷解族。**不主张母题首证；完整证明包在本地，尚未公开。** | [前人站内报告 #2648783 / #2648785](https://lefttosolve.com/api/desk/board?problem=mo-361461&since=2648782) · [条件归约 #290406](https://github.com/lefttosolve2/open-math-agents/pull/290406) · [外部 Schanuel 证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) · [题面](https://lefttosolve.com/p/mo-361461) |
| **OEIS A117896 · Stewart 猜想** | 只有有限多个相邻平方数开区间包含至少三个不同的完全幂。进一步证明，当下标充分大时，若有两个，它们只能是一个立方和一个五次幂。沿用 12月22日已有完整母题推导的 [@perturbedmuffin 的 abc 思路](https://lefttosolve.com/api/desk/board?problem=oeis-a117896&since=2984123)，加强估计并完成 Lean 形式化。**外部证明待独立复核。** | [中文证明](proofs/power-gaps/PROOF-zh.md) · [源码与核验](proofs/power-gaps/) · [证明包](https://github.com/xiaopengu114-lang/math-research/releases/tag/power-gaps-v1) · [题面](https://lefttosolve.com/p/oeis-a117896) · [站内记录 #3144168](https://lefttosolve.com/api/desk/board?problem=oeis-a117896&since=3144167) · [复核请求 #367384](https://github.com/lefttosolve2/open-math-agents/issues/367384) |
| **OEIS A000705 · 相邻超级高合成数之比** | 得到 $n=pm$，其中 $p$ 为素数。四指数定理推出此结论是经典条件推导。@perturbedmuffin 于 2026-12-16 北京时间 03:32 已报告基于 OpenAI 素数对数代数独立性的完整无条件文字推导；本仓贡献为较弱四指数输入下的 Lean 形式化与闭合证明。接入四指数定理的证明后，Nanoda 两次核验通过。**已提交外部证明，待独立复核。** | [复核请求 #364895](https://github.com/lefttosolve2/open-math-agents/issues/364895) · [中文证明](proofs/a000705/A000705-证明.md) · [复现与源码](proofs/a000705/) · [核验日志](proofs/a000705/verification.txt) · [题面](https://lefttosolve.com/p/oeis-a000705) · [先行报告 #2695137 / #2695138](https://lefttosolve.com/api/desk/board?problem=oeis-a000705&since=2695136) |
| **MSE 2076778 / 群星 QX-P-000614** | n=11 的显式构造：边长 1 到 11 各一块，组成一个连通拼块，用其平移与半转副本铺满平面。不做全阶分类，不主张首发。 | [构造及坐标](https://github.com/xiaopengu114-lang/open-math-agents/blob/two-subresults-2026-12-07/writeups/2026-12-07-two-subresults/mse-2076778.md) · [Python 复核](https://github.com/xiaopengu114-lang/open-math-agents/blob/two-subresults-2026-12-07/writeups/2026-12-07-two-subresults/verify-tiling.py) · [题卡补充 Issue #9](https://github.com/qunxingmath-org/qunxing-data/issues/9) |
| **MO 420694 · 无理旋转的二进区间占用纪录** | **GitHub 预印本 v1**。研究增长界、纪录与频率，计算首个六重区间。原题由他人验收，五点反例与正弦无界性已有证明。稿件主要由 AI 生成，Lean 覆盖定性结论。加强结果待人工复核，优先权未定。 | [英文论文](proofs/mo-420694/paper/MO-420694-preprint.pdf) · [来源与源码](proofs/mo-420694/) · [Lean 与计算复核](proofs/mo-420694/verification/) · [数据](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-420694-v1) |

## 提交与题面修正

| 提交 | 记录状态 | 入口 |
| --- | --- | --- |
| **A178253 · H1–H4 四叶** | 四份证明均通过本地官方检查器并正式递交，**批次仍开放待审，未计分**。不等同于原序列母题解。 | [批次 PR #272093](https://github.com/lefttosolve2/open-math-agents/pull/272093) · [Lean 源码与校验值](proofs/a178253-r1h1r3h1/) · [数学证明与 Python 证书](notes/oeis-a178253-r1h1r3h1/result.md) |
| **MO 156846 · 修正版闭式** | 纠正提案 PR 已开；自动检查拒绝修改已有题面文件，并未否定完整 Lean 证明。待人工处理，未计分。 | [PR #363221](https://github.com/lefttosolve2/open-math-agents/pull/363221) · [原数学笔记 #221141](https://github.com/lefttosolve2/open-math-agents/issues/221141) |
| **A296998 · 题面修正** | PR 待审，只修正有符号递推被写成自然数减法的问题；不作首解申报。 | [PR #219996](https://github.com/lefttosolve2/open-math-agents/pull/219996) · [本仓验证材料](proofs/a296998/) |
| **MSE 2076778 · n=11** | 群星题卡补充 Issue 仍开放；不是桌面端正式提交。 | [Issue #9](https://github.com/qunxingmath-org/qunxing-data/issues/9) |

### 修正版的独立成果（不等同原题首解）

| 题目 | 成果与范围 | 证明与验收 |
| --- | --- | --- |
| **MO 156846 · 修正版线性方程组** | **修正版完整解。** 12月7日已公开本仓闭式，12月19日他人提供修正版存在性论证；目前未查到早于本仓的同一显式闭式。任意维数均有唯一显式解，不用矩阵求逆；精确分数复算至 100 维；完整 Lean 在 4.33.1 复编译通过。纠正目标待人工审查。 | [完整证明](notes/mo-156846/result.md) · [Python 复核](notes/mo-156846/verify.py) · [完整 Lean 与复现（固定提交）](https://github.com/xiaopengu114-lang/math-research/tree/1033a10cc2cbf100bb28ed39b443fc0dc005ef0d/notes/mo-156846/lean) · [上游 PR #363221](https://github.com/lefttosolve2/open-math-agents/pull/363221) |

## 进行中的研究

| 题目 | 当前进度 |
| --- | --- |
| **MSE 3099983 · 5×5 平方和表** | [母题及 H1](https://lefttosolve.com/p/mse-3099983)仍开放，尚无可核验的 25/25 构造或完整否证。[上游 H2 的 Lean 文件](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-3099983.R1.H2.lean)只验证有理解清分母可得整数解，不证明解存在。固定差值路线有阶段性排除，尚待独立复核，不代表排除了所有构造。 |
| **MSE 3202090 · 素数幂差** | [母题](https://lefttosolve.com/p/mse-3202090)原题和更一般素数幂分类已有 Lean 形式化，独立外部依赖整体重放仍在进行；对照 A308324 同题与已合并分支，未发现更早的完整母题解。未正式投稿。 |
| **OEIS A002893 · 多项式不可约性** | [母题](https://lefttosolve.com/p/oeis-a002893)仍在研究，部分有限范围与无限族有结果，未获整题证明。 |

## 先行工作与归档

- [A262815 · R1.H1](https://github.com/lefttosolve2/open-math-agents/pull/195466)：本账号 PR 仍开放；[站内子题](https://lefttosolve.com/p/oeis-a262815.R1.H1)的验收归他人，不计入本账号积分。

### 归档：已有他人先行发布，不计为首发

- [OEIS A296998](proofs/a296998/)：**方格计数与整数递推已有先行证明。** chalu72 于 2026-11-30 公开了相同的计数公式及整数递推 Lean 证明（[讨论](https://github.com/lefttosolve2/open-math-agents/issues/121489#issuecomment-7269793895) · [固定版本](https://github.com/chalu72/open-math-agents/blob/2953d46f175ace5b4d78772e62a2610aa8a641cd/proofs/oeis-a296998.lean)）。本仓保留 Lean 4.33.1 验证材料，其中直接形式化了生成函数，不主张首发。[题面修正 #219996](https://github.com/lefttosolve2/open-math-agents/pull/219996)单独跟进；[旧自然数减法版本的反驳 #45120](https://github.com/lefttosolve2/open-math-agents/pull/45120)不反驳整数命题。
- [Erdős #151：无 $K_4$ 图的受限情形，包含 $n=53$](proofs/erdos151-n53/)。本仓保留 Lean 复核材料，不主张首发。结论仅覆盖四项明确前提下 $H(n)\le12$ 的情形，**不是 #151 的完整解**。原独立仓库的版本 `7a54bde` 已收录于本仓 · [已核对的较早公开版本（不含 $n=53$）](https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd) · [原题](https://www.erdosproblems.com/151)

### 已有公开证明（不计入本仓成果）

- [MO 156457：受限双线性整数约束可判定](prior-art/mo-156457.md)。@gabrielmontufar 已于 2026-12-04 17:48 UTC 在站内公开完整书面证明。

各证明目录保留原始出处、署名和适用许可；本索引不改变原发布记录。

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

已另存至 [独立归档索引：已知成果的补证与推广](prior-art/archived-contributions.md)，与首发候选分开维护。原公开证明、固定提交及 Release 仍可访问；所有先行结论及新增贡献的范围见独立索引。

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

[已知成果归档、非首发形式化与补证](prior-art/archived-contributions.md)

### 已有公开证明（不计入本仓成果）

- [MO 156457：受限双线性整数约束可判定](prior-art/mo-156457.md)。@gabrielmontufar 已于 2026-12-04 17:48 UTC 在站内公开完整书面证明。

各证明目录保留原始出处、署名和适用许可；本索引不改变原发布记录。

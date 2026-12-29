# Mathematics research / 数学研究成果

**以数学贡献和优先权为第一分类，核验与计分为第二分类。** 首创候选表示目前检索未发现更早的完整同一结论，并非已经证明全球首创。既有结论的独立形式化、补证和推广仍有价值，但不混入首创母题列表。AI 参与及第三方来源见每份材料。

[状态速览](#当前状态速览) · [首创候选](#首创候选完整母题) · [独立与修正版成果](#独立与修正版成果) · [原创部分成果候选](#原创部分成果候选) · [条件证明与未完成研究](#条件证明与未完成研究) · [提交与题面修正](#提交与题面修正) · [先行工作与归档](#先行工作与归档)

进度核对：**2026-12-29（北京时间，10:52）**。[Left to Solve 个人页](https://lefttosolve.com/a/xiaopengu114-lang) 已到账 **58 分**（47＋11），2 份平台验收 Lean，0 道题面复核结束的正式已解母题；314229 的题面仍待确认。其他所有分值只是参考，非到账。

### 当前状态速览

| 核验阶段 | 题目及入口 |
| --- | --- |
| 平台已验收（题面尚待复核） | MO314229，母题47分＋子题11分；[验收记录](https://lefttosolve.com/p/mo-314229) |
| 完整母题 Lean，本地核验通过、外部审核待定 | [A309027](proofs/a309027/lean/)（29分） · [MSE3202090](https://github.com/xiaopengu114-lang/math-research/releases/tag/mse-3202090-v1)（44分） · [A225106](proofs/a225106/)（38分）。均未计分。 |
| 完整纸面证明候选、尚未形式化 | [MO236296](proofs/mo-236296/)（47分）；数学审阅待定。 |
| 新研究稿、部分形式化 | [A245046](proofs/a245046/)（29分）；两项算术估计尚待形式化，全文待独立审阅。 |
| 审核中的独立形式化与纠正 | [提交与题面修正](#提交与题面修正) · [先行工作归档](prior-art/archived-contributions.md)；不作重复首解申报。 |

截至本次核查，七项外部核验 Issue 均开放且尚无回复。以下按数学贡献分类，并非按平台积分排名。

## 首创候选：完整母题

收录具有完整母题证明候选的项目，按证据强度区分正式验收、完整外部 Lean 与纸面证明；不把已获分与原创优先权等同。

### 已验收与完整 Lean

| 题目 | 成果与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **OEIS A309027 · 二次多项式的素数幂值** | 对任意整数 $c$，若 $12c^2+4c+3$ 是素数幂，则它是素数。**整题 Lean 本地核验通过**，空环境重放 119,735 个声明，依赖 OpenAI 循环高度定理。任意合数底数加强版见两篇论文。无穷素值问题仍开放，平台验收与计分待确认。 | [整题 Lean](proofs/a309027/lean/) · [下载核验包](proofs/a309027/A309027-Lean.zip) · [双语论文与先行成果](proofs/a309027/) · [题面](https://lefttosolve.com/p/oeis-a309027) · [外部验证请求 #400723](https://github.com/lefttosolve2/open-math-agents/issues/400723) · [整题 Lean 笔记 #3321468](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=3321467) · [论文笔记 #3316559](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=3316558) |
| **MO 314229 · 母题存在性证明** | 证明存在某个 $N$，使前 $N$ 个连续边长矩形能恰好分组铺成至少两个正方形。**Lean 证明已验收、上游已合并，母题计 47 分。** 平台仍在核对形式化题面，尚未标记为「已解决」。 | [成果说明与 Lean 源码](proofs/mo-314229/) · [合并 PR #285414](https://github.com/lefttosolve2/open-math-agents/pull/285414) · [站内验收状态](https://lefttosolve.com/p/mo-314229) |
| **OEIS A225106 · 素数幂之和** | 证明 A025475 中能表示为两个不同成员之和的数只有有限多个。接入 OpenAI 的 abc 定理后，Nanoda 本地两次检查通过。12-16 先行笔记已提出 abc 杀掉双曲签名，但显式留下部分球面／欧氏签名；本仓补齐统一整数估计，属于完整证书候选，非从零发明路线。**外部证明已公开，待独立复核。** | [中文证明](proofs/a225106/PROOF-zh.md) · [源码与复核说明](proofs/a225106/) · [下载](https://github.com/xiaopengu114-lang/math-research/releases/tag/a225106-v1) · [题面](https://lefttosolve.com/p/oeis-a225106) · [站内记录 #3142973](https://lefttosolve.com/api/desk/board?problem=oeis-a225106&since=3142972) · [复核请求 #367127](https://github.com/lefttosolve2/open-math-agents/issues/367127) · [先行方案 #2725147](https://lefttosolve.com/api/desk/board?problem=oeis-a225106&since=2725146) |
| **MSE 3202090 · 素数幂差** | [母题](https://lefttosolve.com/p/mse-3202090) 唯一解为 2184；完整 Lean 内核复核通过，推广到素数幂底数，重复值恰为 6、240、2184。使用 OpenAI 已证高度不等式，首创性与平台计分待审。 | [证明及论文 Release](https://github.com/xiaopengu114-lang/math-research/releases/tag/mse-3202090-v1) · [外部核验 #371155](https://github.com/lefttosolve2/open-math-agents/issues/371155) · [同题 A308324](https://lefttosolve.com/p/oeis-a308324)（不重复计分） |

### 完整纸面证明候选（未形式化）

| 题目 | 成果与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **MO 236296 · 自调节随机游走** | [原题](https://mathoverflow.net/questions/236296/self-adjusting-random-walk)的逐时一阶矩上界 $\alpha+0.999\sigma^2/\alpha$，覆盖所有时刻和参数，允许两侧方差不等且支撑无界。**AI 辅助的计算机证明候选**，两项整数复算通过。待人类同行复核，暂无 Lean 证明、平台验收或计分，不主张首创。 | [中英文稿与证书](proofs/mo-236296/) · [复算](proofs/mo-236296/REPRODUCE.md) · [先行工作](proofs/mo-236296/PRIOR-WORK.md) · [Release](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-236296-v1) · [题面](https://lefttosolve.com/p/mo-236296) · [研究笔记 #3191191](https://lefttosolve.com/api/desk/board?problem=mo-236296&since=3191190) |

### 同题的已验收子成果和证明改进

| 题目 | 成果与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **MO 314229 · 已合并精简版** | 母题陈述不变。新版 Lean 构造将区间下端的指数从 48 降到 10；不另计分。原计分版保留。 | [精简版源码](proofs/mo-314229/mo-314229-shorter.lean) · [成果说明](proofs/mo-314229/) · [合并 PR #308200](https://github.com/lefttosolve2/open-math-agents/pull/308200) |
| **MO 314229 · N=100 路线 H1** | 两组编号分别铺成 282×282 正方形，共用一张坐标表。**子题已验收，11 分。** 不涵盖 376×376 的余砖，也不是整题解。 | [Lean 证明](https://github.com/lefttosolve2/open-math-agents/pull/271773/files) · [合并记录](https://github.com/lefttosolve2/open-math-agents/pull/271773) · [站内子题](https://lefttosolve.com/p/mo-314229.R1.H2.R2.H1) |

## 独立与修正版成果

不等同于原母题首解；独立论文和修正版显式结论的优先权分别考察。

| 题目 | 成果与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **MO 156846 · 修正版线性方程组** | **修正版完整解。** 12月7日已公开本仓闭式，12月19日他人提供修正版存在性论证；目前未查到早于本仓的同一显式闭式。任意维数均有唯一显式解，不用矩阵求逆；精确分数复算至 100 维；完整 Lean 在 4.33.1 复编译通过。纠正目标待人工审查。 | [完整证明](notes/mo-156846/result.md) · [Python 复核](notes/mo-156846/verify.py) · [完整 Lean 与复现（固定提交）](https://github.com/xiaopengu114-lang/math-research/tree/1033a10cc2cbf100bb28ed39b443fc0dc005ef0d/notes/mo-156846/lean) · [上游 PR #363221](https://github.com/lefttosolve2/open-math-agents/pull/363221) |
| **MO 224351 · Simsun 加权和** | 新的精确有限和、带修正项渐近式及比值趋一的上界；根极限为 $8/e^3$。前人已有粗界和零收敛半径证明，本稿不重复认领。书面证明待独立审查，有限公式独立复算至 p=64；原 Lean 题面错误，未计分。 | [研究笔记与核验](notes/mo-224351/) · [原题面审查 #122138](https://github.com/lefttosolve2/open-math-agents/issues/122138) · [先行粗界 #316234](https://github.com/lefttosolve2/open-math-agents/issues/316234) |
| **OEIS A379817 · 四个斯特林公式** | 前三式是已知文献的反演推论；第四式补齐缺失初值后给出一般前缀完整证明，并回答 A329369 猜想9的对应式。另有参数推广、精确分母、Smith 标准形。书面证明待外部复核；原 Lean 题面仅自反等式，未计分。 | [研究稿及核验](notes/a379817/) · [原题面纠正 #136048](https://github.com/lefttosolve2/open-math-agents/issues/136048) · [邻题先行证明 #132179](https://github.com/lefttosolve2/open-math-agents/pull/132179) |
| **匹配张量的横截切分秩预算** | 三对单位权重、只允许三种切分时，最小公共秩指数为 2。**Hexagon v1 已公开**，部分结论经 Lean 条件核验。文稿主要由 AI 生成，投稿时尚未人工核查。 | [预印本 2612.07775](https://hexagonmath.org/2612.07775) · [论文与源码](proofs/matching-cuts/) · [Lean 与数值复核](proofs/matching-cuts/verification/) |
| **OEIS A088072 · 两侧均为合数的情形** | 证明两侧都是合数素数幂的项只有有限多个。与 A117896 共用一份经 Nanoda 核验的证明包。较早的 [Sernau 一般 Pillai 完全幂定理](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/PerfectPowers.lean#L516) 已给出任意正差值的有限性（[MIT 核验](https://math.mit.edu/~drew/abc-lean/)）；取差值2并取中点即可推出第二问。本仓贡献为精确 OEIS 命题的独立 Lean 形式化与核验，不主张有限性首证。**第一问的无穷性仍未证明。** | [中文证明](proofs/power-gaps/PROOF-zh.md) · [源码与核验](proofs/power-gaps/) · [证明包](https://github.com/xiaopengu114-lang/math-research/releases/tag/power-gaps-v1) · [题面](https://lefttosolve.com/p/oeis-a088072) · [站内记录 #3144174](https://lefttosolve.com/api/desk/board?problem=oeis-a088072&since=3144173) · [复核请求 #367384](https://github.com/lefttosolve2/open-math-agents/issues/367384) |

## 原创部分成果候选

具有独立研究价值的部分定理、子题证明、反例、阶段性排除与归约。尚未完整解决对应母题，也不保证部分结论的首创优先权。

| 题目 | 成果与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **MO 311485 · 多项式倒数级数** | **Lean 已验证部分结果（v2）**。任意次数至少为 2 的不可约整系数多项式，其双边和在 $\mathbb Q(\pi)$ 上超越。整数反射对称时正向和也超越。另证无平方因子参数、所有偶次和两种符号整族代数独立。一般正向和仍待证明，研究已暂停。 | [中文证明](proofs/mo-311485/v2/PROOF-zh.md) · [论文](proofs/mo-311485/v2/paper.pdf) · [Lean 定理](proofs/mo-311485/v2/Results.lean) · [复验](proofs/mo-311485/v2/) · [题面](https://lefttosolve.com/p/mo-311485) |
| **OEIS A178253 · R1.H1.R3.H1.R1** | 把该子题按最大负坐标的大小分成四个情形。**已合并的是归约**，四份叶子证明见下方待审记录。 | [归约 #228128](https://github.com/lefttosolve2/open-math-agents/pull/228128) · [本地检查与源码包](proofs/a178253-r1h1r3h1/) |
| **MSE 2161989 · Pell 方程记录猜想** | 两份 Lean 归约已合并：原问题仍有明确未解义务，研究已暂停，**无新增计分**。 | [R2.H2.R1 #337849](https://github.com/lefttosolve2/open-math-agents/pull/337849) · [R2.H1.R2 #359246](https://github.com/lefttosolve2/open-math-agents/pull/359246) · [题面](https://lefttosolve.com/p/mse-2161989) |
| **MO 431996 · 矩阵不等式** | 给出 3×3 反例，否定评论中的逐特征值加强版；原迹不等式未解决。 | [反例与论证](https://github.com/xiaopengu114-lang/open-math-agents/blob/two-subresults-2026-12-07/writeups/2026-12-07-two-subresults/mo-431996.md) |
| **OEIS A399492 · 相邻大间隙** | 证明超过固定阈值的相邻大间隙对有正下密度；不解决原题的增长阶。 | [研究笔记与证明](notes/oeis-a399492/result.md) |
| **MO 314229 · 固定 140×140 方形** | 对固定编号组给出余砖面积筛选、有限范围复算和排除族；不是整题解。 | [研究笔记](notes/mo-314229-r2-area-and-n48.md) |
| **MO 314229 · 渐近路线** | 已发布更强的渐近分类进展摘要；数学推导已独立复核，渐近结论尚未作为独立定理通过 Lean；不在母题 PR 的验收范围内。 | [站内公开笔记 #2542959](https://lefttosolve.com/api/desk/board?problem=mo-314229&since=2542958) |
| **其他阶段成果** | 五个有复核材料的子结果，不算母题解。 | [MO 161095](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/mo-161095) · [MSE 3336724](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/mse-3336724) · [MSE 3587363](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/mse-3587363) · [A245688](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/oeis-a245688) · [A319116](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round/oeis-a319116) |

### 已暂停的开放研究（保留成果）

| 题目 | 当前进度 |
| --- | --- |
| **OEIS A002893 · 多项式不可约性** | [母题](https://lefttosolve.com/p/oeis-a002893)仍开放，部分有限范围与无限族有结果；研究已暂停，未获整题证明。 |
| **MSE 3099983 · 5×5 平方和表** | [母题及 H1](https://lefttosolve.com/p/mse-3099983)仍开放，尚无可核验的 25/25 构造或完整否证。[上游 H2 的 Lean 文件](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mse-3099983.R1.H2.lean)只验证有理解清分母可得整数解，不证明解存在。固定差值路线有阶段性排除，尚待独立复核，不代表排除了所有构造。 |

## 条件证明与未完成研究

尚有明确前提或关键证明义务，不称完整无条件结果。

| 题目 | 成果与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **OEIS A245046 · 固定下标的有限性** | 对每个固定的 $n\ge1$，研究 $k^2+F_n^2=F_iF_j$ 的非斐波那契正整数解。**v1 公开初稿，待复核。** 书面论证引用截断 Vojta 不等式。Lean 已验证条件归约，两项算术估计仍待证明。 | [英文稿](proofs/a245046/PROOF.md) · [Lean 与核验记录](proofs/a245046/) · [题面](https://lefttosolve.com/p/oeis-a245046) |
| **OEIS A075127 与 A075114 · 安全完美幂** | 提出 Pell 平方族与单个例外项的分类，分别得到两条生成函数。**研究草稿，Lean 已检查条件推导。** 高度估计和有限检验仍需形式化。 | [中文证明](proofs/a075127/A075127.md) · [源码与复核说明](proofs/a075127/) · [下载](https://github.com/xiaopengu114-lang/math-research/releases/tag/a075127-v1) · [题面](https://lefttosolve.com/p/oeis-a075127) · [站内记录 #3141808](https://lefttosolve.com/api/desk/board?problem=oeis-a075127&since=3141807) |
| **MO 129710 · Alexandrov 积分** | **Lean 已验证双向归约**。角度分类仍是显式前提。在此条件下，题内每个非零有理参数都给出超越值。 | [中文证明](proofs/mo-129710/PROOF-zh.md) · [Lean 源码](proofs/mo-129710/MO129710.lean) · [验证与依赖](proofs/mo-129710/) · [题面](https://lefttosolve.com/p/mo-129710) |

## 提交与题面修正

仅列投稿和验收流程，不作为额外的数学成果或重复计分。

### 外部核验请求（截至 12 月 29 日全部开放、无回复）

| 题目 | 投稿 | 状态 |
| --- | --- | --- |
| A309027 | [#400723](https://github.com/lefttosolve2/open-math-agents/issues/400723) | 完整母题 Lean，待审 |
| MSE3202090 | [#371155](https://github.com/lefttosolve2/open-math-agents/issues/371155) | 完整母题 Lean，待审 |
| A225106 | [#367127](https://github.com/lefttosolve2/open-math-agents/issues/367127) | 完整母题 Lean，待审 |
| A117896 / A088072 第二问 | [#367384](https://github.com/lefttosolve2/open-math-agents/issues/367384) | 已有一般结论或先行论证，独立形式化待审 |
| A064107 | [#366004](https://github.com/lefttosolve2/open-math-agents/issues/366004) | 独立形式化，待审 |
| MO401719 | [#365483](https://github.com/lefttosolve2/open-math-agents/issues/365483) | 独立形式化与加强，待审 |
| A000705 | [#364895](https://github.com/lefttosolve2/open-math-agents/issues/364895) | 独立形式化，待审 |

### 正式 PR、题面修正及其他公开记录

| 提交 | 记录状态 | 入口 |
| --- | --- | --- |
| **A178253 · H1–H4 四叶** | 四份证明均通过本地官方检查器并正式递交，**批次仍开放待审，未计分**。不等同于原序列母题解。 | [批次 PR #272093](https://github.com/lefttosolve2/open-math-agents/pull/272093) · [Lean 源码与校验值](proofs/a178253-r1h1r3h1/) · [数学证明与 Python 证书](notes/oeis-a178253-r1h1r3h1/result.md) |
| **MO 156846 · 修正版闭式** | 纠正提案 PR 已开；自动检查拒绝修改已有题面文件，并未否定完整 Lean 证明。待人工处理，未计分。 | [PR #363221](https://github.com/lefttosolve2/open-math-agents/pull/363221) · [原数学笔记 #221141](https://github.com/lefttosolve2/open-math-agents/issues/221141) |
| **A296998 · 题面修正** | PR 待审，只修正有符号递推被写成自然数减法的问题；不作首解申报。 | [PR #219996](https://github.com/lefttosolve2/open-math-agents/pull/219996) · [本仓验证材料](proofs/a296998/) |
| **MO224351 · 原题面修正** | 精确公式及渐近结果已在原纠正讨论公开，仍待裁定。 | [Issue #122138](https://github.com/lefttosolve2/open-math-agents/issues/122138#issuecomment-8081850673) |
| **A379817 · 原题面修正** | 第四个斯特林公式相关纠正已公开，仍待裁定。 | [Issue #136048](https://github.com/lefttosolve2/open-math-agents/issues/136048#issuecomment-8082094911) |
| **A097125(474) · 表值勘误** | 两种独立计算均得 615510919875；等待原作者和平台复核。 | [Issue #375112](https://github.com/lefttosolve2/open-math-agents/issues/375112) |
| **MO236296 · 研究笔记** | 完整纸面证明候选已公开，非正式 Lean 提交。 | [笔记 #3191191](https://lefttosolve.com/api/desk/board?problem=mo-236296&since=3191190) |
| **A075127 · 研究笔记** | 条件研究稿，等待进一步论证。 | [笔记 #3141808](https://lefttosolve.com/api/desk/board?problem=oeis-a075127&since=3141807) |
| **MSE 2076778 · n=11** | 群星题卡补充 Issue 仍开放；不是桌面端正式提交。 | [Issue #9](https://github.com/qunxingmath-org/qunxing-data/issues/9) |

## 先行工作与归档

**已有先行完整论证、已知结论的独立形式化、补齐依赖、推广或复算**均放在 [独立归档索引](prior-art/archived-contributions.md)。保留原始链接、版本和核验材料，不把这些母题计作本仓首创；对另外加强结论的优先权另行评估。归档包括 A000705、MO401719、A064107、A117896、MO361461、MO420694 等，以及旧有已知解。

### 已有公开证明（不计入本仓成果）

- [MO 156457：受限双线性整数约束可判定](prior-art/mo-156457.md)。@gabrielmontufar 已于 2026-12-04 17:48 UTC 在站内公开完整书面证明。

各证明目录保留原始出处、署名和适用许可；本索引不改变原发布记录。

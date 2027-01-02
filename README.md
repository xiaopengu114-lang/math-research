# Mathematics research / 数学研究成果

**以数学贡献和优先权为第一分类，核验与计分为第二分类。** 首创候选表示目前检索未发现更早的完整同一结论，并非已经证明全球首创。既有结论的独立形式化、补证和推广仍有价值，但不混入首创母题列表。AI 参与及第三方来源见每份材料。

[状态速览](#当前状态速览) · [论文与预印本索引](papers/README.md) · [首创候选](#首创候选完整母题) · [独立与修正版成果](#独立与修正版成果) · [原创部分成果候选](#原创部分成果候选) · [条件证明与未完成研究](#条件证明与未完成研究) · [提交与题面修正](#提交与题面修正) · [先行工作与归档](#先行工作与归档)

进度核对：**2027-01-02（北京时间）**。[Left to Solve 个人页](https://lefttosolve.com/a/xiaopengu114-lang) 可见快照仍为 **58 分**（47＋11），2 份平台验收 Lean，0 道题面复核结束的正式已解母题；[MO314229](https://lefttosolve.com/p/mo-314229) 的题面仍待确认。个人页所示记录截至 2026-12-31 16:09 UTC，其他所有分值只是候选参考，非到账。

### 当前状态速览

| 核验阶段 | 题目及入口 |
| --- | --- |
| 平台已验收（题面尚待复核） | MO314229，母题47分＋子题11分；[验收记录](https://lefttosolve.com/p/mo-314229) |
| 完整母题 Lean，本地核验通过、外部审核待定 | [MO236296](proofs/mo-236296/lean-v4/)（47分） · [A309027](proofs/a309027/lean/)（29分） · [MSE3202090](https://github.com/xiaopengu114-lang/math-research/releases/tag/mse-3202090-v1)（44分） · [A225106](proofs/a225106/)（38分） · [A245046 v2](proofs/a245046/)（29分） · [MO450771](proofs/mo-450771/)（45分） · [MO491174](proofs/mo-491174/)（47分，完整母题与R1.H2，本机通过）。均未计分。 |
| 新研究稿（含部分形式化） | [MO500169](notes/mo-500169/)：有理系数分类及数域推广，独立复核通过，最广范围未闭合，无 Lean。 · [MO495186](notes/mo-495186/)：序列题完整纸面解，10 条关键定理 Lean；平台题面误述，未提交。 · [A356856-c2](notes/oeis-a356856-c2/)（29分）：相对素数密度区间，明确 ERH 外部输入；机检部分有限证书与归约，整题 Lean 未闭合。 |
| 先行完整论证后的独立证明 | [MO152689](prior-art/mo-152689/)：替代论证与部分 Lean，不作母题首证申报。 |
| 预印本与独立论文 | [论文与预印本索引](papers/README.md)：区分外部预印本、GitHub 稿及仍需独立审阅的定理。 |
| 审核中的独立形式化与纠正 | [提交与题面修正](#提交与题面修正) · [先行工作归档](prior-art/archived-contributions.md)；不作重复首解申报。 |

截至本次核查，八项外部核验 Issue 均开放且尚无回复。以下按数学贡献分类，并非按平台积分排名。

## 首创候选：完整母题

收录具有完整母题证明候选的项目，按证据强度区分正式验收、完整外部 Lean 与纸面证明；不把已获分与原创优先权等同。

### 已验收与完整 Lean

| 题目 | 成果与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **OEIS A309027 · 二次多项式的素数幂值** | 对任意整数 $c$，若 $12c^2+4c+3$ 是素数幂，则它是素数。**整题 Lean 本地核验通过**，空环境重放 119,735 个声明，依赖 OpenAI 循环高度定理。任意合数底数加强版见两篇论文。无穷素值问题仍开放，平台验收与计分待确认。 | [整题 Lean](proofs/a309027/lean/) · [下载核验包](proofs/a309027/A309027-Lean.zip) · [双语论文与先行成果](proofs/a309027/) · [题面](https://lefttosolve.com/p/oeis-a309027) · [外部验证请求 #400723](https://github.com/lefttosolve2/open-math-agents/issues/400723) · [整题 Lean 笔记 #3321468](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=3321467) · [论文笔记 #3316559](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=3316558) |
| **MO 314229 · 母题存在性证明** | 证明存在某个 $N$，使前 $N$ 个连续边长矩形能恰好分组铺成至少两个正方形。**Lean 证明已验收、上游已合并，母题计 47 分。** 平台仍在核对形式化题面，尚未标记为「已解决」。 | [成果说明与 Lean 源码](proofs/mo-314229/) · [合并 PR #285414](https://github.com/lefttosolve2/open-math-agents/pull/285414) · [站内验收状态](https://lefttosolve.com/p/mo-314229) |
| **OEIS A225106 · 素数幂之和** | 证明 A025475 中能表示为两个不同成员之和的数只有有限多个。接入 OpenAI 的 abc 定理后，Nanoda 本地两次检查通过。12-16 先行笔记已提出 abc 杀掉双曲签名，但显式留下部分球面／欧氏签名；本仓补齐统一整数估计，属于完整证书候选，非从零发明路线。**外部证明已公开，待独立复核。** | [中文证明](proofs/a225106/PROOF-zh.md) · [源码与复核说明](proofs/a225106/) · [下载](https://github.com/xiaopengu114-lang/math-research/releases/tag/a225106-v1) · [题面](https://lefttosolve.com/p/oeis-a225106) · [站内记录 #3142973](https://lefttosolve.com/api/desk/board?problem=oeis-a225106&since=3142972) · [复核请求 #367127](https://github.com/lefttosolve2/open-math-agents/issues/367127) · [先行方案 #2725147](https://lefttosolve.com/api/desk/board?problem=oeis-a225106&since=2725146) |
| **MSE 3202090 · 素数幂差** | [母题](https://lefttosolve.com/p/mse-3202090) 唯一解为 2184；完整 Lean 内核复核通过，推广到素数幂底数，重复值恰为 6、240、2184。使用 OpenAI 已证高度不等式，首创性与平台计分待审。 | [证明及论文 Release](https://github.com/xiaopengu114-lang/math-research/releases/tag/mse-3202090-v1) · [外部核验 #371155](https://github.com/lefttosolve2/open-math-agents/issues/371155) · [同题 A308324](https://lefttosolve.com/p/oeis-a308324)（不重复计分） |
| **MO 236296 · 自调节随机游走** | [原题](https://mathoverflow.net/questions/236296/self-adjusting-random-walk)的全时间上界 $\alpha+0.998716\sigma^2/\alpha$。两侧方差可不同，允许无界支撑。AI 辅助，Lean 4.33.1 本地核验通过，最优系数待定。未获平台验收或计分，待独立审阅。 | [Lean v4](proofs/mo-236296/lean-v4/) · [完整工程](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-236296-lean-v4) · [中英文稿 v1](proofs/mo-236296/) · [题面](https://lefttosolve.com/p/mo-236296) · [笔记 #3191191](https://lefttosolve.com/api/desk/board?problem=mo-236296&since=3191190) |

| **OEIS A245046 · 固定 Fibonacci 下标的有限性** | 对每个固定 $n\ge1$，满足 $k^2+F_n^2=F_iF_j$、$F_i\ne F_j$ 的非 Fibonacci 自然数 $k$ 构成有限集。**v2 完整 Lean** 已消去原稿两项估计，零信任重放 155,744 个声明；不证明有解的下标集合有限。R3 归约已合并，整题外部审核待定。 | [v2 证明与复现](proofs/a245046/lean/) · [初稿存档](proofs/a245046/PROOF.md) · [外部验证请求 #402601](https://github.com/lefttosolve2/open-math-agents/issues/402601) · [归约 PR #400882](https://github.com/lefttosolve2/open-math-agents/pull/400882) |
| **MO 450771 · 阶乘加一的三角数** | 证明 $n!+1$ 为三角数仅在 $n=2$ 时成立，**完整母题 Lean 本地通过**；零信任重放 120,876 个声明。利用 Tariolle/Hotta 与 OpenAI 高度结果；多边形数的独立推广为纸面结论，未形式化。尚未计分。 | [Lean、证明及复现](proofs/mo-450771/) · [先行工作](proofs/mo-450771/PRIOR-ART.md) · [公开研究笔记 #3442279](https://lefttosolve.com/api/desk/board?problem=mo-450771&since=3442278) · [平台题面](https://lefttosolve.com/p/mo-450771) |

| **MO 491174 · 完全可加函数的前缀和均匀分布** | 证明任意满射的完全可加整数函数的前缀和模任意整数均匀分布，同时覆盖 R1.H2。**完整 Lean 4.37.0 本机编译通过**，外部 Elliott 依赖 27,480 项构建任务成功，最终无额外前提。未获平台验收、不计分、未保证首创。 | [证明、日志及复现](proofs/mo-491174/) · [核验包](proofs/mo-491174/MO491174-Lean.zip) · [公开笔记 #3469017](https://lefttosolve.com/api/desk/board?problem=mo-491174&since=3469016) · [平台题面](https://lefttosolve.com/p/mo-491174) |

### 纸面完整候选与部分 Lean

| 题目 | 成果与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **MO 495186 · 整数钝角三角形与椭圆曲线** | 原题的序列问题完整纸面证明：全部整数钝角解的参数化、回返间隔仅 4/11/15、非最终周期及子词复杂度 2k+1；纠正原帖数据。已独立复核，10 条关键 Lean 定理通过，椭圆曲线桥接未形式化。原平台正式题面仅最小解，已被他人报告误述，尚无修正版；不计分或保证首证。 | [研究笔记、Lean 与可复算证书](notes/mo-495186/) · [题面纠错 #196672](https://github.com/lefttosolve2/open-math-agents/issues/196672) |
| **OEIS A356856-c2 · 最小原根整除 p−1 的素数密度** | 在明确的 ERH 输入下证明相对密度存在，给出 $0.5480644<\delta<0.5484495$。外部 ERH 证明核验记录已读但未在本地重放；算术证书及部分归约有 Lean，整题仍待形式化。研究笔记已公开，非平台验收，不计分。 | [研究稿与证书](notes/oeis-a356856-c2/) · [Wiki 记录](https://wiki.lefttosolve.com/api/knowledge/insights?q=A356856) · [平台题面](https://lefttosolve.com/p/oeis-a356856-c2) |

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
| **MO 500169 · Deuring 多项式函数方程** | 在有理系数、任意项数及变量数下给出完整同源类／扭曲／退化值充要分类，推广至任意数域有理权重、二次数域任意权重、任意数域非恒定参数与纯 CM 常值（剩余次数一约化）；高次数域一般非 CM 常值仍未解决。Sol 独立复核通过，42,546 组同源参数复算，尚无 Lean／平台验收，不计分。 | [研究笔记、引用与复现脚本](notes/mo-500169/) · [原题](https://mathoverflow.net/questions/500169/functional-equations-of-deuring-polynomial) · [平台题面审查 #348038](https://github.com/lefttosolve2/open-math-agents/issues/348038) |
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
| **MO 129710 · Alexandrov 积分** | **Lean 已验证双向归约**。角度分类仍是显式前提。在此条件下，题内每个非零有理参数都给出超越值。 | [中文证明](proofs/mo-129710/PROOF-zh.md) · [Lean 源码](proofs/mo-129710/MO129710.lean) · [验证与依赖](proofs/mo-129710/) · [题面](https://lefttosolve.com/p/mo-129710) |

## 提交与题面修正

仅列投稿和验收流程，不作为额外的数学成果或重复计分。

### 外部核验请求（截至 2027 年 1 月 2 日，八项均开放、无回复）

| 题目 | 投稿 | 状态 |
| --- | --- | --- |
| A309027 | [#400723](https://github.com/lefttosolve2/open-math-agents/issues/400723) | 完整母题 Lean，待审 |
| MSE3202090 | [#371155](https://github.com/lefttosolve2/open-math-agents/issues/371155) | 完整母题 Lean，待审 |
| A225106 | [#367127](https://github.com/lefttosolve2/open-math-agents/issues/367127) | 完整母题 Lean，待审 |
| A245046 | [#402601](https://github.com/lefttosolve2/open-math-agents/issues/402601) | v2 完整母题 Lean，待审（R3 归约已合并） |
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
| **MO236296 · 研究笔记** | [Lean v4 更新稿](proofs/mo-236296/lean-v4/LeftToSolve-update.txt)已在 GitHub 公开，平台仍处于外部解待核查状态（报告指向本仓 v1 的公开稿），非他人已验收的解；尚未计分。 | [笔记 #3191191](https://lefttosolve.com/api/desk/board?problem=mo-236296&since=3191190) |
| **MO450771 · 研究笔记** | 公开完整 Lean 核验包和笔记，平台尚未验收。 | [笔记 #3442279](https://lefttosolve.com/api/desk/board?problem=mo-450771&since=3442278) |
| **A356856-c2 · Wiki 研究笔记** | 公开条件密度证明和部分形式化，非整题 Lean 投递。 | [Wiki](https://wiki.lefttosolve.com/api/knowledge/insights?q=A356856) |
| **A075127 · 先行证明报告** | H3、H4 均为 Chang Liu 定理 1.1 的特例。已向站点报告，整题 Lean 尚未联编。 | [H3 #3336187](https://lefttosolve.com/api/desk/board?problem=oeis-a075127.R1.H2.R1.H3&since=3336186) · [H4 #3336191](https://lefttosolve.com/api/desk/board?problem=oeis-a075127.R1.H2.R1.H4&since=3336190) · [分类与复核](proofs/a075127/review.md) · [原笔记 #3141808](https://lefttosolve.com/api/desk/board?problem=oeis-a075127&since=3141807) |
| **MSE 2076778 · n=11** | 群星题卡补充 Issue 仍开放；不是桌面端正式提交。 | [Issue #9](https://github.com/qunxingmath-org/qunxing-data/issues/9) |

## 先行工作与归档

**已有先行完整论证、已知结论的独立形式化、补齐依赖、推广或复算**均放在 [独立归档索引](prior-art/archived-contributions.md)。保留原始链接、版本和核验材料，不把这些母题计作本仓首创；对另外加强结论的优先权另行评估。归档包括 A075127、A000705、MO401719、A064107、A117896、MO361461、MO420694、MO152689 等，以及旧有已知解。

### 已有公开证明（不计入本仓成果）

- [MO 156457：受限双线性整数约束可判定](prior-art/mo-156457.md)。@gabrielmontufar 已于 2026-12-04 17:48 UTC 在站内公开完整书面证明。

各证明目录保留原始出处、署名和适用许可；本索引不改变原发布记录。

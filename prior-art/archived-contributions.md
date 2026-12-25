# 已知成果的独立形式化、补证与推广归档

[返回主成果索引](../README.md) · 2026-12-26

此索引单独归档已有人解、已知推论或存在先行完整论证的项目；本仓新增的严格形式化、加强定理和独立验证仍保留，以免混入首发候选。既有公开源码、固定提交和 Release 保持原地址，避免破坏已引用的链接。六组近期材料另做了本机独立备份，逐文件 SHA-256 一致；A117896 与仍有独立部分成果的 A088072 共用同一完整证明包，不重复发布。

## 已有先行工作：补证与推广

母题已有论证、经典条件推导、相关先行解或明确已验收的结果；独立形式化、补齐依赖、纠正后的显式解、加强结论与新参数族仍有单独价值。下表不宣称母题首证；各新增部分的优先权另行考察。

| 题目 | 结论与范围 | 证明、笔记与复核 |
| --- | --- | --- |
| **MO 401719 · Lagarias 比值** | 证明原帖第四问的单射性。全体比值在代数数及其复对数生成的域上线性无关，不同下标对应值的商在该域上超越。@perturbedmuffin 已于 12 月 16 日 05:34 给出由 Schanuel 推出的母题单射性文字论证；本仓完整 Lean 与线性无关性、商超越性为加强结果，首发优先权另核。**外部 Lean 证明已公开，待独立复核。** | [先行论证 #2699895](https://lefttosolve.com/api/desk/board?problem=mo-401719&since=2699894) · [中文证明](../proofs/mo-401719/MO-401719.pdf) · [源码与验证](../proofs/mo-401719/) · [下载](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-401719-v1) · [题面](https://lefttosolve.com/p/mo-401719) · [站内记录 #3137115](https://lefttosolve.com/api/desk/board?problem=mo-401719&since=3137114) · [复核请求 #365483](https://github.com/lefttosolve2/open-math-agents/issues/365483) |
| **OEIS A064107 · $e^e$ 的简单连分数** | 证明展开无限且不最终周期。2026-11-28 已有由 $e^e$ 超越性及连分数经典定理推出本命题的记录；OpenAI 于 12-12 发布 $e^e$ 的超越性 Lean 证明。本仓独立闭合连分数形式化，Nanoda 本地检查通过。**外部 Lean 证明已公开，待独立复核。** | [先行推导 #96344](https://lefttosolve.com/api/desk/board?problem=oeis-a064107&since=96343) · [OAI 更强定理](https://github.com/openai/math/blob/2c4c41bc28c6b9ea621a8ca587988cfff55c269c/lean/OAI/NumberTheory/Transcendence/Exponential/Powers.lean) · [中文证明](../proofs/a064107/PROOF-zh.md) · [源码与验证](../proofs/a064107/) · [下载](https://github.com/xiaopengu114-lang/math-research/releases/tag/a064107-v1) · [题面](https://lefttosolve.com/p/oeis-a064107) · [站内记录 #3138919](https://lefttosolve.com/api/desk/board?problem=oeis-a064107&since=3138918) · [复核请求 #366004](https://github.com/lefttosolve2/open-math-agents/issues/366004) |
| **MO 361461 · 对数乘积比值** | 2026-12-15 @perturbedmuffin 已报告由 Schanuel 定理推出原题的完整文字论证；此前另有四指数条件归约。本仓研究用较弱的四指数定理接合完整 Lean，Nanoda 两次检查 134,243 条声明通过；推广为允许完全幂时有理性的充要条件，另构造带系数等式的无穷解族。**不主张母题首证；完整证明包已在本地单独校验归档，尚未公开。** | [前人站内报告 #2648783 / #2648785](https://lefttosolve.com/api/desk/board?problem=mo-361461&since=2648782) · [条件归约 #290406](https://github.com/lefttosolve2/open-math-agents/pull/290406) · [外部 Schanuel 证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) · [题面](https://lefttosolve.com/p/mo-361461) |
| **OEIS A117896 · Stewart 猜想** | 只有有限多个相邻平方数开区间包含至少三个不同的完全幂。进一步证明，当下标充分大时，若有两个，它们只能是一个立方和一个五次幂。沿用 12月22日已有完整母题推导的 [@perturbedmuffin 的 abc 思路](https://lefttosolve.com/api/desk/board?problem=oeis-a117896&since=2984123)，加强估计并完成 Lean 形式化。**外部证明待独立复核。** | [中文证明](../proofs/power-gaps/PROOF-zh.md) · [源码与核验](../proofs/power-gaps/) · [证明包](https://github.com/xiaopengu114-lang/math-research/releases/tag/power-gaps-v1) · [题面](https://lefttosolve.com/p/oeis-a117896) · [站内记录 #3144168](https://lefttosolve.com/api/desk/board?problem=oeis-a117896&since=3144167) · [复核请求 #367384](https://github.com/lefttosolve2/open-math-agents/issues/367384) |
| **OEIS A000705 · 相邻超级高合成数之比** | 得到 $n=pm$，其中 $p$ 为素数。四指数定理推出此结论是经典条件推导。@perturbedmuffin 于 2026-12-16 北京时间 03:32 已报告基于 OpenAI 素数对数代数独立性的完整无条件文字推导；本仓贡献为较弱四指数输入下的 Lean 形式化与闭合证明。接入四指数定理的证明后，Nanoda 两次核验通过。**已提交外部证明，待独立复核。** | [复核请求 #364895](https://github.com/lefttosolve2/open-math-agents/issues/364895) · [中文证明](../proofs/a000705/A000705-证明.md) · [复现与源码](../proofs/a000705/) · [核验日志](../proofs/a000705/verification.txt) · [题面](https://lefttosolve.com/p/oeis-a000705) · [先行报告 #2695137 / #2695138](https://lefttosolve.com/api/desk/board?problem=oeis-a000705&since=2695136) |
| **MSE 2076778 / 群星 QX-P-000614** | n=11 的显式构造：边长 1 到 11 各一块，组成一个连通拼块，用其平移与半转副本铺满平面。不做全阶分类，不主张首发。 | [构造及坐标](https://github.com/xiaopengu114-lang/open-math-agents/blob/two-subresults-2026-12-07/writeups/2026-12-07-two-subresults/mse-2076778.md) · [Python 复核](https://github.com/xiaopengu114-lang/open-math-agents/blob/two-subresults-2026-12-07/writeups/2026-12-07-two-subresults/verify-tiling.py) · [题卡补充 Issue #9](https://github.com/qunxingmath-org/qunxing-data/issues/9) |
| **MO 420694 · 无理旋转的二进区间占用纪录** | **GitHub 预印本 v1**。研究增长界、纪录与频率，计算首个六重区间。原题由他人验收，五点反例与正弦无界性已有证明。稿件主要由 AI 生成，Lean 覆盖定性结论。加强结果待人工复核，优先权未定。 | [英文论文](../proofs/mo-420694/paper/MO-420694-preprint.pdf) · [来源与源码](../proofs/mo-420694/) · [Lean 与计算复核](../proofs/mo-420694/verification/) · [数据](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-420694-v1) |

## 先行工作与归档

- [A262815 · R1.H1](https://github.com/lefttosolve2/open-math-agents/pull/195466)：本账号 PR 仍开放；[站内子题](https://lefttosolve.com/p/oeis-a262815.R1.H1)的验收归他人，不计入本账号积分。

### 归档：已有他人先行发布，不计为首发

- [OEIS A296998](../proofs/a296998/)：**方格计数与整数递推已有先行证明。** chalu72 于 2026-11-30 公开了相同的计数公式及整数递推 Lean 证明（[讨论](https://github.com/lefttosolve2/open-math-agents/issues/121489#issuecomment-7269793895) · [固定版本](https://github.com/chalu72/open-math-agents/blob/2953d46f175ace5b4d78772e62a2610aa8a641cd/proofs/oeis-a296998.lean)）。本仓保留 Lean 4.33.1 验证材料，其中直接形式化了生成函数，不主张首发。[题面修正 #219996](https://github.com/lefttosolve2/open-math-agents/pull/219996)单独跟进；[旧自然数减法版本的反驳 #45120](https://github.com/lefttosolve2/open-math-agents/pull/45120)不反驳整数命题。
- [Erdős #151：无 $K_4$ 图的受限情形，包含 $n=53$](../proofs/erdos151-n53/)。本仓保留 Lean 复核材料，不主张首发。结论仅覆盖四项明确前提下 $H(n)\le12$ 的情形，**不是 #151 的完整解**。原独立仓库的版本 `7a54bde` 已收录于本仓 · [已核对的较早公开版本（不含 $n=53$）](https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd) · [原题](https://www.erdosproblems.com/151)


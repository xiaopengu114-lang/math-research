# Mathematics research / 数学研究成果

这里集中收录可复核的证明材料。每项写明结论边界、来源和状态；不把部分结果或第三方证明计为新解。

## 重点成果 · MO 156846

**修正版的完整解。** 对原作者给出的正确加权常数，在任意维数下都能直接写出唯一解，无需矩阵求逆。已复核数学证明，并以精确分数验证第 1–100 维。

[完整证明](notes/mo-156846/result.md) · [复核脚本](notes/mo-156846/verify.py) · [Left to Solve 上游 Issue #221141](https://github.com/lefttosolve2/open-math-agents/issues/221141)

**状态：** 已公开并提交上游，尚未获站内接收或计分。旧 Lean 题面反驳的是常数印错的版本，与此解答不冲突。

## 归档：已有他人先行发布，不计为首发

- [OEIS A296998](proofs/a296998/)：**方格计数与整数递推已有先行证明。** chalu72 于 2026-11-30 公开了相同的计数公式及整数递推 Lean 证明（[讨论](https://github.com/lefttosolve2/open-math-agents/issues/121489#issuecomment-7269793895) · [固定版本](https://github.com/chalu72/open-math-agents/blob/2953d46f175ace5b4d78772e62a2610aa8a641cd/proofs/oeis-a296998.lean)）。本仓保留 Lean 4.33.1 验证材料，其中直接形式化了生成函数，不主张首发。[题面修正 #219996](https://github.com/lefttosolve2/open-math-agents/pull/219996)单独跟进；[旧自然数减法版本的反驳 #45120](https://github.com/lefttosolve2/open-math-agents/pull/45120)不反驳整数命题。
- [Erdős #151：无 $K_4$ 图的受限情形，包含 $n=53$](proofs/erdos151-n53/)。本仓保留 Lean 复核材料，不主张首发。结论仅覆盖四项明确前提下 $H(n)\le12$ 的情形，**不是 #151 的完整解**。原独立仓库的版本 `7a54bde` 已收录于本仓 · [已核对的较早公开版本（不含 $n=53$）](https://github.com/SanskarX10/palomar-erdos151/tree/71e8ad9a24d8239e4a28acc28155cf387be6a9dd) · [原题](https://www.erdosproblems.com/151)

## 已有公开证明（不计入本仓成果）

- [MO 156457：受限双线性整数约束可判定](prior-art/mo-156457.md)。@gabrielmontufar 已于 2026-12-04 17:48 UTC 在站内公开完整书面证明。

## 阶段成果

[已公开的研究笔记及复核脚本](https://github.com/xiaopengu114-lang/open-math-agents/tree/d672894576a0a63fdbf87b303429b6c13e0caec2/writeups/2026-12-07-short-round)保留在原 fork，不计为整题解。各证明目录保留原始出处、署名和适用许可；此汇总仓库不改变原发布记录。

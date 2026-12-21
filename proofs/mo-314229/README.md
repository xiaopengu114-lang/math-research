# MO 314229 · 用连续边长矩形铺正方形

[原题](https://mathoverflow.net/questions/314229/tiling-squares-with-oblongs)问：是否存在正整数 $N$，能把 $1×2, 2×3, …, N×(N+1)$ 这些矩形分成至少两组，每组恰好铺成一个正方形，每块矩形恰好使用一次？

**答案是存在。** 归档文件的最后一条定理 `OMA.solution` 对应 Left to Solve 的原题形式化陈述。证明通过构造尺度、处理两端，再用编号互不重叠的局部替换处理中央区间来得到所需分组。

- [本仓 Lean 源码](mo-314229.lean) · [原始提交的固定快照](https://github.com/xiaopengu114-lang/open-math-agents/blob/6bd4494219aaf5b08a8cee02d63d0b1943266a5d/proofs/mo-314229.lean)
- [上游 PR #285414](https://github.com/lefttosolve2/open-math-agents/pull/285414) · [通过的 Lean 检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/49114419933/job/151081330277)
- 源码为原提交逐字节副本（Git blob `441a134ce66ee205f1052c236a25fed5aefc9de5`）。它依赖上游的 `OMAStatements.S_mo_314229`，不是独立的 Lean 项目；复现请用上游提交及其检查环境。

## 精简版（2026-12-20 合并）

- [本仓精简版 Lean 源码](mo-314229-shorter.lean) · [上游 PR #308200](https://github.com/lefttosolve2/open-math-agents/pull/308200) · [上游合并版本](https://github.com/lefttosolve2/open-math-agents/blob/fe22134b06f8af1f04e427da35e1772c470bdc2d/proofs/mo-314229.lean#L12799-L12810)
- 精简版逐字节保留上游合并源码（Git blob `d3784a6104a44c2c4cf9bb6136dd8bfbe924b7e9`），原先计分的版本也保留。复现应在各自的上游提交和检查环境中进行。
- 新版的 Lean 引理 `family` 把构造区间的下端从 $2^j j^{48}$ 降到 $2^j j^{10}$，上端仍为 $2^j j^{91}$。对充分大的 $j$，当 $N$ 落在该区间且 $N\not\equiv 1\pmod 4$ 时，构造至少 $2^j$ 个正方形。全体充分大 $N$ 的渐近结论尚未另写成独立 Lean 定理；指数 10 也不是最优性结论。
- 母题的正式陈述未改，精简版不另计分。

## 验收与后续进度（2026-12-21，北京时间）

- **母题：Lean 证明已验收，上游于 2026-12-15 07:18 UTC 合并，计 47 分。** [上游合并记录](https://github.com/lefttosolve2/open-math-agents/pull/285414) · [站内题目页](https://lefttosolve.com/p/mo-314229) · [个人记分记录](https://lefttosolve.com/a/xiaopengu114-lang)
- 平台仍在核对 Lean 形式化题面与 MathOverflow 原题是否一致，题目尚未在站内标记为「已解决」。此前 [N=100 路线的 H1 子题](https://github.com/lefttosolve2/open-math-agents/pull/271773)的 11 分单独计算。
- 验收范围仅为母题的存在性结论，不给出最小 $N$。[更强的渐近分类](https://lefttosolve.com/api/desk/board?problem=mo-314229&since=2542958)的数学推导已独立复核，但尚未作为独立定理通过 Lean，不属于此次验收。

原题由 Bernardo Recamán Santos 提出，形式化题面由 @max-otc 编写，部分铺砌引理改自 [RGerhardt-Pressmind 的归约 #174452](https://github.com/lefttosolve2/open-math-agents/pull/174452)。证明提交者：@xiaopengu114-lang，使用 Codex 辅助。归档源码保留原署名及 [Apache-2.0 许可](LICENSE)与 [上游声明](NOTICE)。

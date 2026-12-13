# MO 314229 · 用连续边长矩形铺正方形

[原题](https://mathoverflow.net/questions/314229/tiling-squares-with-oblongs)问：是否存在正整数 $N$，能把 $1×2, 2×3, …, N×(N+1)$ 这些矩形分成至少两组，每组恰好铺成一个正方形，每块矩形恰好使用一次？

**答案是存在。** 归档文件的最后一条定理 `OMA.solution` 对应 Left to Solve 的原题形式化陈述。证明通过构造尺度、处理两端，再用编号互不重叠的局部替换处理中央区间来得到所需分组。

- [本仓 Lean 源码](mo-314229.lean) · [原始提交的固定快照](https://github.com/xiaopengu114-lang/open-math-agents/blob/6bd4494219aaf5b08a8cee02d63d0b1943266a5d/proofs/mo-314229.lean)
- [上游 PR #285414](https://github.com/lefttosolve2/open-math-agents/pull/285414) · [通过的 Lean 检查](https://github.com/lefttosolve2/open-math-agents/actions/runs/49114419933/job/151081330277)
- 源码为原提交逐字节副本（Git blob `441a134ce66ee205f1052c236a25fed5aefc9de5`）。它依赖上游的 `OMAStatements.S_mo_314229`，不是独立的 Lean 项目；复现请用上游提交及其检查环境。

截至 2026-12-13，原题证明已通过上游机器检查，PR 尚未合并，原题分数未确认。已计 11 分的是 [N=100 路线的 H1 子题](https://github.com/lefttosolve2/open-math-agents/pull/271773)。本归档不声称给出最小 $N$，也不声称证明[渐近分类笔记](https://lefttosolve.com/api/desk/board?problem=mo-314229&since=2542958)里的更强结论。

原题由 Bernardo Recamán Santos 提出，形式化题面由 @max-otc 编写，部分铺砌引理改自 [RGerhardt-Pressmind 的归约 #174452](https://github.com/lefttosolve2/open-math-agents/pull/174452)。证明提交者：@xiaopengu114-lang，使用 Codex 辅助。归档源码保留原署名及 [Apache-2.0 许可](LICENSE)与 [上游声明](NOTICE)。

# Dyadic occupancy records for irrational rotations

**Zhihe Wang** · MO 420694 · GitHub 预印本 v1 · 2026-12-26（北京时间） · math.NT

[英文论文 · 12 页](paper/MO-420694-preprint.pdf) · [TeX 源码](paper/main.tex) · [中文研究笔记](verification/MO-420694.md) · [复核说明](verification/README.md) · [数据与附件](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-420694-v1)

给定数列 $2^{-n}\sin^2 n$，记 $X_k$ 为落在 $[2^{-k-1},2^{-k}]$ 中的不同数值个数。已知 $X_k$ 无界。要等到哪个区间才能第一次见到六个点？知道出现至少 $r+1$ 个点的频率，能否反推出第一次出现 $r$ 个点的位置？

## 论文的主要结论

- **最大占用数。** 对每个整数 $K\ge3$，前 $K$ 个正编号区间中最大的 $X_k$ 只能是 $\log_2^* K-1$ 或 $\log_2^* K$，两种情况都出现无穷多次。这里 $\log_2^*$ 表示迭代取以 2 为底的对数，直到结果不超过 1 所需的次数。
- **纪录与频率。** 令 $R_r$ 为第一个有至少 $r$ 个点的正编号区间，$p_r$ 为这类区间的自然密度。对充分大的 $r$，把 $2\log_2(c_0/p_{r+1})$ 四舍五入就能恢复 $R_r$，其中 $c_0=2(1-1/\sqrt{2})/\pi$。更强的单次返回递推在几乎所有旋转步长下成立，稿件没有把该递推直接用于 $1/\pi$。
- **一般旋转。** 第 2 至 4 节处理多个区间与有理相位平移的加权计数。第 4.2 节说明[算术张量几何相关的曲线周期域结果](https://github.com/openai/math/blob/main/lean/docs/382.md)怎样给出更精确的纪录斜率与分布误差。最大占用数的双边界及频率反推公式不依赖这个额外输入。
- **精确计算。** 第 5、6 节分别给出五重和六重首次性的证明。下表在第六重一栏列出编号的十进制位数，完整编号见 [R6 数据包](https://github.com/xiaopengu114-lang/math-research/releases/download/mo-420694-v1/MO-420694-R6.zip)。

| 序列 | 首个三重区间 | 首个四重区间 | 首个五重区间 | 首个六重编号的位数 |
|---|---:|---:|---:|---:|
| 正弦平方 | 8 | 55 | 823,116,029 | 123,891,307 |
| 余弦平方 | 19 | 311 | 1,191,892,412 | 123,891,309 |

## 先行工作与核验范围

[Anthony 的原帖](https://mathoverflow.net/questions/420694)和 [Left to Solve 题面](https://lefttosolve.com/p/mo-420694)是研究起点。[Aryan-Poonacha](https://github.com/lefttosolve2/open-math-agents/pull/96923) 已给出正方向五点见证，[evstki](https://github.com/lefttosolve2/open-math-agents/pull/146793) 已证明正弦占用数无界，且可令全部下标超过给定门槛。另见 [BillyBlaz](https://github.com/lefttosolve2/open-math-agents/pull/158080)、[pankajarm](https://github.com/lefttosolve2/open-math-agents/pull/180516) 和 [ddanila](https://github.com/lefttosolve2/open-math-agents/pull/236770) 的证明。原题由他人完成验收，本归档不重复申报，不计入本账号积分。

本版仅存放于 GitHub，未经同行评审。加强结论的优先权尚未确定。作者提出研究方向并要求选择和继续研究问题。OpenAI Codex（GPT-6）完成具体选题、检索、推导、程序、形式化和初稿。数学论证、引用及计算仍待独立人工复核，见[复核清单](review.md)。

| 内容 | 本地核验记录 |
|---|---|
| 无界性、正余弦联合命中、任意长的连续区间 | [三份 Lean 文件](verification/)在 Lean 4.33.1 和指定 Mathlib 版本下编译并重放。九项公理检查均只列出 `propext`、`Classical.choice`、`Quot.sound`。 |
| 首次编号与数值表 | [复核日志](verification/verification.txt)包含有理区间、整数圆周率证书、两个十进制编号反推格基等检查。轻量验证依赖格基区间，完整验证需重算或反推格基。 |
| 定量定理和外部输入 | 由正文论证。未形式化整篇论文，未在本地重放上游全部逼近定理。 |

## Reproduction

This GitHub preprint extends earlier public counterexamples and the unboundedness proof. The computations do not establish priority. Independent human review of the quantitative arguments is pending.

From `proofs/mo-420694/verification/` run the quick checks with Python 3.9 or later. No large data files or external Python packages are needed for these commands.

```sh
python paper_tables.py
python sixth/light_check.py
python sixth/digit_bound.py sixth/digits.json
```

See [verification/README.md](verification/README.md) for the pinned Lean setup, full integer proof and inverse check. The [verification archive](https://github.com/xiaopengu114-lang/math-research/releases/download/mo-420694-v1/MO-420694-verification.zip) reproduces that directory, including its checksum file. The [record summary](verification/sixth/digits.json) gives file digests and the first and last 60 digits of each sixth record.

To rebuild the paper, run the following command three times in `paper/`. The [source archive](paper/MO-420694-pdfLaTeX.zip) contains only `main.tex`.

```sh
pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error main.tex
```

Check the [repository file hashes](SHA256SUMS) from this project directory with `sha256sum -c SHA256SUMS` on a checkout preserving original line endings. The [release asset hashes](RELEASE-SHA256SUMS) cover the PDF, source archive, verification archive and separate integer data.

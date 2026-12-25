# MO 420694 · 独立复核清单

以下问题供作者和读者独立核查。已在本机通过的程序测试列在最后。建议先读[英文稿](paper/MO-420694-preprint.pdf)第 1、5、6 页，抓住主张和适用条件，再读各段证明。第 6 节的超大整数运算可以最后核对。

## 数学论证

- [ ] **第 1、6 页，计数对象。** 原题取不同实数、整数下标与闭区间。一般旋转定理取正下标数、左开右闭区间。能否用 $e^{2i}$ 的超越性解释弧度情形为何没有端点与重复值？为什么负下标只改变有限个正区间？对照 $X_2$ 的负下标 $-3$ 和 $Y_4$ 的 $-11$。
- [ ] **第 2–3 页，定理 3。** 合并多个区间时应固定 $e=k-n$，真实偏移是 $e+j$。核对不同有理平移只会在有界的 $e$ 处冲突。再独立推出相邻大偏移要指数增长，且可以按指定标记嵌套窗口。每一轮需要 $W$ 个偏移，因此系数为 $1/W$。
- [ ] **第 4 页，引理 4。** 用 $h=d-j$ 数出每个旧窗口至多 $4h$ 条长度 $a_d/h$ 的坏弧。代数弧度情形请逐项核对 [Cijsouw–Waldschmidt 定理 1，第 173 页](https://www.numdam.org/item/CM_1977__34_2_173_0.pdf#page=2) 的非零性、次数、高度和对数分支。这里必须同时控制所有 $j<d$。
- [ ] **第 5 页，定理 5。** 能否不看正文推导不交并？关键是第 $r+1$ 个命中偏移 $d$ 恰有 $r$ 个先行命中。若改成至少 $r$ 个，窗口会被重复计数。再核对为什么正弦与余弦都由上一重的正弦纪录控制。
- [ ] **第 5–6 页，间距与递推。** 令 $R=R_r$、$S=R_{r-1}$。逐步推导下一候选距离至少是常数乘 $R^{1/w^2}$，再通过尾和恢复四舍五入公式。定理 7 使用了比无理性指数等于 2 更强的对数下界。不可把“几乎所有步长”的精确递推直接用于 $1/\pi$。
- [ ] **第 6–7 页，额外的算术输入。** 阅读 [π 的无理性指数预印本](https://github.com/openai/math/tree/main/preprints/The-irrationality-exponent-of-pi-is-2-September-24-2026) 与[曲线周期域定理](https://github.com/openai/math/blob/main/lean/OAI/NumberTheory/Transcendence/CurvePeriods/ApproximationAndSubspace.lean#L60-L64)。核对上半圆积分与代数系数。外部定理未在本地完整重放。不使用这些结果时仍有定理 1、3、5、7，以及用一般 $\nu$ 表达的推论 6。
- [ ] **第 8–9 页，有限证书和塔界。** 复算唯一五团、四个正弦候选、九个余弦候选。核对 $PW-QV=1$，以及选用 [Mahler 界](https://ems.press/books/dms/252/4986) 时分母至少为 2。核对第 6 个偏移至少为 $B$ 与第 6 个整数区间远大于 $B$ 的区别。
- [ ] **第 10–12 页，计算辅助证明。** 确认行列式为 $-1$ 可保证整格完备，余弦要求 $h$ 偶、$m$ 奇。复算 $|a|\le3$ 和 $|b|\le22$，用附表核对 20 个点的筛选。最后检查整数级数余项、缩放区间以及从两条十进制答案反推出格基的步骤。

## 程序和数据

解压[复核附件](https://github.com/xiaopengu114-lang/math-research/releases/download/mo-420694-v1/MO-420694-verification.zip)后，按照根目录 `README.md` 操作。小规模检查只用 Python 标准库。

```sh
python paper_tables.py
python sixth/light_check.py
python sixth/digit_bound.py sixth/digits.json
```

- [ ] 亲自核对输出。小规模核验仍把高精度格基区间作为输入。若保留第 6 节，建议再运行 `cert_pi.py` 和 `invert_record.py`，核对真实的整数输入。[完整数据](https://github.com/xiaopengu114-lang/math-research/releases/download/mo-420694-v1/MO-420694-R6.zip)解压后约 248 MB。
- [ ] 了解三份 Lean 证明的范围。可在装有 elan 的环境中按包内说明运行 `lake update`、`lake exe cache get`、`lake build`。看清每个定理的量词和结论，并确认定性定理没有被写成整篇形式化。

## 文献与贡献

- [ ] 对照[原帖](https://mathoverflow.net/questions/420694)、[已有五点反例](https://github.com/lefttosolve2/open-math-agents/pull/96923)和[已有无界证明](https://github.com/lefttosolve2/open-math-agents/pull/146793)，核实相关表述及其余公开提交和题面链接。对照[Kim 与 Seo](https://doi.org/10.1088/0951-7715/16/5/318)和[Chaika 与 Constantine](https://arxiv.org/abs/1201.0941)说明问题区别，避免声称已穷尽文献。
- [ ] 复核署名、研究贡献、AI 参与范围和文献归属。对加强结果的原创性和优先权保持审慎。

## 自动核验记录

- 三个本地 Lean 模块以固定版 Mathlib 缓存重新编译并重放，九项公理报告只列出 `propext`、`Classical.choice`、`Quot.sound`。
- 图中 1 至 6 阶团数依次为 322、327、106、25、1、0。第六重矩形中有 20 个候选。使用论文展示的 15 位小数及其误差也能复核筛选结果。
- 两个十进制文件反推得到的格基、行列式、奇偶性、相位和候选顺序均通过。较小的五重对照试验中，人为修改圆周率、奇偶性或把编号加一均会被拒绝。
- 源码包在空目录中禁用 shell escape 后编译。人工审阅项仍待核查。

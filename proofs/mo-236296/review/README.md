# MO236296 · Review of the finite verification

**Scope.** AI-assisted code review and fresh executions on a separate byte-for-byte copy of the 15 files listed in [INPUTS.sha256](INPUTS.sha256). The target is the uniform estimate

$$
 \mathbb E |Z_n| \le \alpha + (999/1000)\,\sigma^2/\alpha .
$$

This report covers the finite inequalities and their interface with the written argument. Human peer review, Lean verification and platform acceptance remain outstanding. This review makes no claim of priority.

## Reproducing the checks

Run from the parent directory containing `certificate/` and `review/`. If this directory has another name, replace `review/` in the optional commands accordingly. Use Python 3.10 or later with assertions enabled. The two primary commands use only the standard library. The manifest hashes the input bytes, including line endings. A checkout with automatic text conversion can differ from the original files. Where available, `sha256sum -c review/INPUTS.sha256` checks all 15 files.

```sh
python -B -X utf8 -u certificate/verify_low_exact.py
python -B -X utf8 -u certificate/verify_rational.py --workers 4
```

Optional cross-checks, also using the standard library, are included in this directory.

```sh
python -B -X utf8 -u review/cross_low.py
python -B -X utf8 -u review/cross_budget.py
python -B -X utf8 -u review/cross_stage.py
python -B -X utf8 -u review/cross_faces.py --workers 8
```

Optional checks using NumPy and a C compiler with signed 128-bit integers follow. In these commands `clang` denotes the compiler executable. Both programs create temporary shared libraries.

```sh
python -B -X utf8 -u certificate/verify_high.py --trap --cc clang
python -B -X utf8 -u certificate/audit_exact.py --workers 6 --cc clang
```

The reruns used 64-bit CPython 3.12.14 on Windows 11 x86-64. The optional compiled checks used NumPy 2.3.5 and Clang 22.1.4, target x86_64-w64-windows-gnu. Recorded times include competing workloads. All eight listed commands completed with exit status zero. The logs preserve standard output with line endings normalized to LF. All standard-error streams were empty.

## Results

* [Low variance](standard-low.log) covers seven closed bands with common endpoints, from 0 to 3/2. It checked 20,040 profiles, 59,259 accepted rectangles and 143,330 shift searches. The largest upper bound rounded upward was **0.9899959**.
* [High variance](standard-high.log) covers five bands in $m=1/(1+s)$ for $0<m\le 2/5$. It checked 150 unreflected witnesses, 561 vertices and 986 triangles. Its largest upper bound rounded upward was **0.998921154**.

| $m$ band | Standard-library upper bound | Optional compiled upper bound |
|---|---:|---:|
| $(0,0.07]$ | 0.998146211 | 0.998158522 |
| $[0.07,0.16]$ | 0.998144061 | 0.998158819 |
| $[0.16,0.26]$ | 0.998921154 | 0.998935888 |
| $[0.26,0.34]$ | 0.998613132 | 0.998627667 |
| $[0.34,0.40]$ | 0.998257216 | 0.998271898 |

The [compiled run](fast.log) used the signed-overflow trap option for the C functions. That option does not instrument NumPy arithmetic. The [integer audit](audit.log) treated the C output as proposed values, checking 2,215,412,464 local interval inequalities and the endpoint polynomials with arbitrary-precision arithmetic. It then reused the optional verifier's NumPy aggregation and triangle code. The compiled and audited routes share components. Both use the same input coefficients as the primary high-variance check, which computes all maxima without the C library or NumPy.

The low-variance multiplier applies to $s=\sigma^2/\alpha^2$, yielding $1+0.99s$ in drift units. The high-variance bound applies to the entire normalized expectation, yielding $0.999(1+s)\le1+0.999s$ in drift units. Both ranges cover $s=3/2$. The deterministic case $s=0$ is handled analytically.

## What was checked at the interface

**Low variance.** The compactified coordinates retain signed first moments above the last node. The second signed mean and its cuts were verified together with the end and interior cases of the drift difference. In [cross_low.py](cross_low.py), the old mean is treated as a free variable. Supports of size at most three are enumerated using active planes from the height, drift-difference and second-mean families. Gauss–Jordan elimination confirms exactly the same 20,040 profiles. The [log](cross-low.log) also gives 29,928 checks on the grid primitives, including branch junctions and the reciprocal endpoint.

For negative centered deviations the first-passage term uses the current side and its own budget. Positive deviations use the opposite side with no budget subtraction. The sign of the linear shift is reversed between those two cases. The reserve for $\beta_i\ge0$ uses the upper endpoint of the rectangle and that for $\beta_i<0$ uses the lower endpoint. The shift vanishes when the band starts at zero. The extra $6/N^2$ at $N=128$ pays for a one-sided curvature bound of 48. Accepted rectangles require both budgets simultaneously. If the maximum subdivision depth is reached without a valid budget, the run raises an exception.

[cross_budget.py](cross_budget.py) reuses the checked nodes and profiles, reconstructs the history coefficients by differencing their prefix bounds, evaluates $g$ directly in its two branches and uses $2^{46}$ upper rounding with a separate rational shift search. It checks the area of the accepted rectangles on each branch. The [additional run](cross-budget.log) accepted 59,259 rectangles with largest upward-rounded bound 0.989995286. Different rounding may lead to different subdivisions.

**High variance.** The band lower endpoints round down in $2^{20}$ units. The minimum layer duration covers the corresponding upper edge. Derivatives interpolate linearly, their integrals are quadratic, both sides have matched derivatives at zero before the terminal layer, and the outer rays have slope one. The position grid contains the knots of both consecutive layers. Each translated knot inside a mesh interval is inserted before bounding the quadratic. The zero-step limit in the first band includes the opposite-side curvature at the origin for positive inward steps. The other bands use the direct small-step allowance. On the terminal ray, the gap has nonnegative slope. Finite pieces split at 16 and use degree-four Bernstein tests with subdivision. Inconclusive subdivision rejects a trial.

The reciprocal-step grid has 737 positive and 737 negative nodes and a common infinite endpoint. The tail charges use upward square-root and logarithm bounds. The Abel recurrence includes both endpoint-variation costs. The common layer widths permit the mixtures at a fixed state. A nonconstant supporting line for the state cost must have nonnegative intercept and slope and dominate every mesh value. A constant supporting line is the maximum over those values. The dual integral bound floors subtracted terms, including those with a negative denominator, and rounds added costs upward. When the lower endpoint is zero, the two moment-dual coefficients vanish. Elsewhere $2048c_*\ge|p_*|$ handles the two unbounded reciprocal rays. Vertex weights sum to $2^{18}$. Signed edge corrections are included before testing the whole triangle.

[cross_stage.py](cross_stage.py) independently integrates the supplied derivatives. It recovers each tested quadratic from its values at both endpoints and its midpoint, including all translated knots. This diagnostic covers 620 selected position slices and 246,042 interval tests. It separately integrates the tail pieces at all 3,685 positive band-node pairs and compares 45 instances of the occupation cost with a direct dynamic program on heights. See the [slice log](cross-stage.log). This diagnostic samples slices. The primary verifier and the additional integer audit perform the exhaustive position checks.

[cross_faces.py](cross_faces.py) shares the primary computation through the vertex and edge coefficients. It then checks all 100,962 within-band pairs of triangles for separating edges, verifies containment and total area, and certifies all 986 face bounds by recursive subdivision. For a quadratic $Q=\sum_i u_i z_i+\sum_{i<j}h_{ij}z_i z_j$ on $\sum_i z_i=1$, write twice the proposed gap as a homogeneous quadratic form. Its matrix has diagonal entries $2L-2u_i$ and off-diagonal entries $2L-u_i-u_j-h_{ij}$. Nonnegative entries certify the bound $Q\le L$. A negative off-diagonal entry prompts bisection of the corresponding edge. The resulting 2,252 subtriangles, at depth at most 25, certify the per-band bounds in the table without solving any stationarity equations. See the [geometry log](cross-faces.log).

## 中文复核摘要

本次采用独立副本复跑。上面的命令从包含 `certificate/` 和 `review/` 的目录执行。若目录改名，请相应替换命令中的 `review/`。要求 Python 3.10 或更高版本，不得禁用断言。输入共 15 个文件，清单见 [INPUTS.sha256](INPUTS.sha256)。这是 AI 辅助的程序检查，覆盖有限算术部分及其与书面证明的接口。尚无人工同行评审、Lean 内核核验或平台验收。本记录不作优先权声明。

* [小方差原核验器](standard-low.log)在七段上核验 20,040 种顶点组合、59,259 个矩形和 143,330 次移心搜索，最大向上舍入系数为 **0.9899959**。独立高斯消元核对全部顶点和 29,928 个网格基本值，另用 $2^{46}$ 刻度重算预算，得到 0.989995286。已查两种方向、两侧参数、正负预算的端点、零下端的移心限制，以及曲率补偿 $6/N^2$。
* [大方差原核验器](standard-high.log)在五带上覆盖 150 组原始辅助函数、561 个顶点与 986 个三角形，最大全片上界为 **0.998921154**。已查位置网格、移位断点、零与无穷两端、四次终端条件、尾部费用、占用费用、分布参数范围、顶点混合及双线性边修正。独立中点法另验 620 个完整位置剖面和 246,042 个二次区间。分离轴与面积法复核覆盖，再用二次齐次型分片证明表中各带上界。
* [快速版](fast.log)和[任意精度逐片审计](audit.log)得到 **0.998935888**。逐片审计检查了 2,215,412,464 个区间。这两条辅助路径共享部分代码。正文的两个主核验器只依赖 Python 标准库。
* 小方差界作用于方差项系数，大方差界作用于整个归一化一阶矩。两段在 $s=3/2$ 衔接。由于 $0.999(1+s)\le1+0.999s$，复算结果满足原题所需的系数。以上日志不能替代将无限维问题化为有限检验的解析证明。

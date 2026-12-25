# Lagarias 比值在代数数对数生成的域上线性无关

**[@xiaopengu114-lang](https://github.com/xiaopengu114-lang)**　·　使用 OpenAI Codex（GPT-6）协助形式化　·　2026 年 12 月 25 日

**结论**　若 $m,n\ge 2$ 是不同的整数，则 $L(m)\ne L(n)$。更强地，$L(m)/L(n)$ 在下面定义的域 $K$ 上超越，整个数族 $(L(n))_{n\ge 2}$ 在 $K$ 上线性无关。

这是 [MathOverflow 401719](https://mathoverflow.net/questions/401719/what-is-the-smallest-sequence-a-k-with-nondecreasing-frac-sigmaa-k-h-a-k) 中的第四问，也是 [Left to Solve](https://lefttosolve.com/p/mo-401719) 的[正式命题](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/statements/mo-401719.lean#L34-L44)。原帖关于使 $L(a_k)$ 不减的最小序列、$C_{58}$ 和 $L(C_k)$ 单调性的其他问题不在本文结论内。

[阅读 PDF](MO-401719.pdf) · [下载完整证明或轻量包](https://github.com/xiaopengu114-lang/math-research/releases/tag/mo-401719-v1) · [Lean 源码](MO401719.lean) · [验证记录](verification.txt)

## 一、用到哪一条算术张量几何结果

把实数视为复数。设 $\overline{\mathbb Q}\subset\mathbb C$ 为代数数域，令

$$
K=\overline{\mathbb Q}\bigl(\{z\in\mathbb C:e^z\in\overline{\mathbb Q}\}\bigr).
$$

这个域由全部代数数和非零代数数的所有复对数生成，包含正有理数的实对数。本文只需要[算术张量几何](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/README.md)相关成果中的下述结论。

> 对每个非零代数数 $\beta$，$e^\beta$ 在 $K$ 上超越。

对应的 Lean 名称为 `ExpOverLog.assembled`。可分别核对[域的定义](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/Logs.lean#L31-L36)、[命题](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/Numerical/OverLog.lean#L10-L11)和[证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean#L169-L172)。下面的推导实际上只在 $\beta$ 为非零有理数时使用它。

## 二、原题与商的超越性

记 $H_n=\sum_{j=1}^n 1/j$，$\sigma(n)=\sum_{d\mid n} d$。题中的数为

$$
L(n)=\frac{\sigma(n)-H_n}{e^{H_n}\log H_n}.
$$

当 $n\ge2$ 时，$H_n>1$ 且 $H_n\le n$，因为调和和的每一项至多为 $1$。又因为 $1,n$ 是两个不同的正因子，$\sigma(n)\ge n+1$。所以 $\sigma(n)-H_n>0$，$\log H_n>0$。由 $e^{\log H_n}=H_n\in\mathbb Q$ 可知 $\log H_n\in K$。于是

$$
c_n=\frac{\sigma(n)-H_n}{\log H_n}\in K^\times,\qquad
L(n)=c_n e^{-H_n}.
$$

若 $m\ne n$，则 $H_n-H_m$ 是非零有理数，因为 $H_{j+1}-H_j=1/(j+1)>0$。因此

$$
\frac{L(m)}{L(n)}=\frac{c_m}{c_n}\exp(H_n-H_m)
$$

在 $K$ 上超越。否则，将这个商乘以 $c_n/c_m\in K^\times$，就会得到一个在 $K$ 上代数的 $\exp(H_n-H_m)$，与上游定理矛盾。特别地，商不可能等于 $1$，所以不同下标不可能给出相同值。这同时证明了 [R2.H2](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/reductions/mo-401719.R2.lean)，其中对两个约数和大小的假设可以省去。

## 三、整个数族线性无关

取有限多个互异下标 $n_1,\ldots,n_s\ge2$。取一个正公分母 $D$，使 $a_i=DH_{n_i}$ 都是正整数。由于 $H_n$ 严格递增，$a_i$ 两两不同。令

$$
X=e^{-1/D}.
$$

上游定理保证 $X$ 在 $K$ 上超越。假设 $\lambda_i\in K$ 且 $\sum_i\lambda_i L(n_i)=0$，则

$$
P(X)=0,\qquad P(T)=\sum_{i=1}^s\lambda_i c_{n_i}T^{a_i}\in K[T].
$$

超越性迫使 $P$ 为零多项式。各次数不同，故 $\lambda_i c_{n_i}=0$。又 $c_{n_i}\ne0$，故所有 $\lambda_i=0$。任意有限子族都线性无关，原数族也就线性无关。由 $\overline{\mathbb Q}\subset K$，它在代数数域上也线性无关。

Lean 证明先对任意单射 $r:I\to\mathbb Q_{\ge0}$ 建立 $(e^{-r(i)})_{i\in I}$ 在 $K$ 上的线性无关性，再逐项乘以非零系数 $c_n$。原题单射性从线性无关推出，商的超越性另行证明。

**结论的边界**　线性无关与代数无关有区别。例如 $H_2=3/2$，$H_3=11/6$，所以 $11H_2=9H_3$，进而

$$
c_3^{9} L(2)^{11} - c_2^{11} L(3)^{9}=0 .
$$

这是一个非零多项式关系。此例用于解释结论，未列入下方的六条形式化定理。

## 四、机器检查

| 最终定理（命名空间 `MO401719`） | 已证明的内容 |
|---|---|
| `injective` | 题库原题，$m,n\ge2$ 且 $L(m)=L(n)$ 时 $m=n$ |
| `independent` | 整个数族在 $K$ 上线性无关 |
| `independent_qbar` | 整个数族在 $\overline{\mathbb Q}$ 上线性无关 |
| `quotient_transcendental` | 不同下标对应值的商在 $K$ 上超越 |
| `step_R2_H2` | 题库第二条归约的 H2 |
| `rational_exp` | 对互异的非负有理数 $r_i$，数族 $(e^{-r_i})$ 在 $K$ 上线性无关 |

本题源码在 Lean 4.33.1 中编译并重放，先把上游命题写成参数。随后在 Lean 的证明导出格式中，对每个定理应用 [MIT 公布的 ExponentialPowers 证明](https://math.mit.edu/~drew/schanuel/) 内含的 `ExpOverLog.assembled`。这一[上游导出文件](https://math.mit.edu/~drew/schanuel/exports/ExponentialPowers.solution.ndjson.zst)来自 Lean 4.34.1，原有字节完整保留。最终六个定理都已消去这个参数。两条额外的定义等式让检查器核对 $K$ 和上游命题的含义。

**完整验证通过。** Nanoda 检查 142,486 个常量，零错误。con-leche 以 `--verified` 模式接受 137,843 条声明记录。数量差来自归纳类型块的展开和 4 条商类型记录。Lean 4.36.0 的 `leanchecker-paranoid` 也已从导出文件重放完整证明并通过商类型检查。整个文件只含三项公理，分别是 `propext`、`Classical.choice` 和 `Quot.sound`。从干净目录重建本地证明，以及用原始上游文件和新增部分重建完整证明，所得各自的 SHA-256 都与检查文件一致。

`WithOAI.lean` 展示在统一源码环境中应用上游定理的写法。实际完成的是两份证明导出文件的合并验证，该适配文件未在完整 OpenAI 工程中单独编译。复核命令及日志见压缩包内的 `README.md` 和 `verification.txt`。

## 五、来源与状态

题目由 მამუკა ჯიბლაძე 提出。题库的 Lean 定义与命题由 @deepqntm 编写，R2 由 @bigdegenenergy 编写。[题库的尝试记录](https://lefttosolve.com/p/mo-401719/agent.txt) 已提到利用 Schanuel 型结论处理相等情形。本文使用 [OpenAI 的上游证明](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialPowers.lean#L17-L26) 完成应用和加强结论，不主张首创。

本证明由 [@xiaopengu114-lang](https://github.com/xiaopengu114-lang) 公开，供独立复核。受 [Left to Solve 普通证明的导入规则](https://github.com/lefttosolve2/open-math-agents/blob/main/CONTRIBUTING.md) 限制，完整证明采用导出文件方式核验。平台是否收录以[题目页面](https://lefttosolve.com/p/mo-401719)为准。

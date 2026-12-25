# A064107 的连分数无限且不最终周期

**@xiaopengu114-lang** 与 OpenAI Codex 合作完成

[OEIS 原题](https://oeis.org/A064107) · [Left to Solve](https://lefttosolve.com/p/oeis-a064107) · [Lean 命题](https://github.com/lefttosolve2/open-math-agents/blob/36824b72b1a3fd93c17e1c291b2175d1fcd8d73b/statements/oeis-a064107.lean)

设 \(x=e^e=\exp(\exp 1)\)。结论是它的简单连分数有无限多项，而且从任何位置起都不可能以任何正整数为周期。题面把整数部分记作第 0 项。

## 超越性输入

记 \(K=\overline{\mathbb Q}(\{z\in\mathbb C:\exp z\in\overline{\mathbb Q}\})\)。使用 OpenAI 的 [ExpOverLog.assembled](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Proofs/ExponentialAndLogarithmIndependence.lean#L169-L172)。该定理断言，当 \(\beta\) 是非零代数数时，\(\exp\beta\) 在 \(K\) 上超越。

取 \(\beta=1\)，可知 \(e\) 在 \(K\) 上超越。若 \(x\) 是代数数，则由 \(\exp(e)=x\)，有 \(e\in K\)，矛盾。因此 \(x\) 超越。这个超越性结论已有[公开的形式证明与核验记录](https://math.mit.edu/~drew/schanuel/)。这里给出的是它在 A064107 上的应用。

## 连分数部分

令 \(x_0=x,\ a_n=\lfloor x_n\rfloor,\ x_{n+1}=1/(x_n-a_n)\)。每个 \(x_n\) 都超越。否则由 \(x_n=a_n+1/x_{n+1}\) 向前倒推会得到代数数 \(x\)。更精确地说，从超越的 \(x_n\) 减去整数仍然超越且非零，取倒数也仍然超越。这就证明了算法永不终止，且当 \(n\ge1\) 时 \(x_n>1,\ a_n\ge1\)。

假设从下标 \(N\) 起有周期 \(p\ge1\)。从 \(x_N\) 和 \(x_{N+p}\) 开始的所有部分商逐项相同，所以两串收敛分数也逐项相同。利用简单连分数收敛到本数的定理，得到 \(x_N=x_{N+p}\)。这一步用到了无限多项相同。

记
\[
\begin{pmatrix}A&B\\ C&D\end{pmatrix}
=\prod_{i=N}^{N+p-1}\begin{pmatrix}a_i&1\\1&0\end{pmatrix},
\]
其中矩阵按下标从小到大依次右乘。首个矩阵的底行为 \((1,0)\)，以后每多一项底行就从 \((C,D)\) 变成 \((Ca_i+D,C)\)，且新添的 \(a_i\ge1\)。所以 \(C>0,\ D\ge0\)，这也涵盖 \(p=1\) 和 \(N=0\)。

把连续 \(p\) 步的递推合并，得到
\[
x_N(Cx_{N+p}+D)=Ax_{N+p}+B.
\]
代入 \(x_{N+p}=x_N\)，得到
\[
Cx_N^2+(D-A)x_N-B=0.
\]
由于 \(C>0\)，这是一个非零整系数二次多项式，与 \(x_N\) 超越矛盾。故不存在最终周期。整个连分数论证也适用于任意实超越数。

## 形式证明的范围

Lean 文件先证明由外部定理推出原题的蕴含。合并导出文件时，把外部定理的实际证明项代入该蕴含，形成无额外假设的 A064107.solution。对照题面，第一项正是整数部分，其后每项是相应部分分母。外部定理、题面定义和连分数收敛定理均归原作者。此处不主张超越性定理或经典周期判别的首创权。平台积分以其单独审核为准。

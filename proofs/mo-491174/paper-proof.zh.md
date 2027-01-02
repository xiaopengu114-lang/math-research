**最终结论：肯定答案成立。** 经第三轮批判性复核，我没有发现需要撤回的数学步骤。下述证明解决原题及正式声明中无限素数支撑的碰撞估计。拟态分支给出了初等、无条件的证明。非拟态分支引用 Pouly 已登记的任意阶普通 Elliott 定理，其书面版与形式化版的依赖须加以区分。

## 一、题面及先证核对

[MO 原题](https://mathoverflow.net/questions/491174) 与[正式声明](https://raw.githubusercontent.com/lefttosolve2/open-math-agents/main/statements/mo-491174.lean) 数学等价。后者在自然数上定义 \(f\)，但完全可加性、满射性和求和只涉及正整数，故 \(f(0)\) 任意无影响。

本轮查得的最新 [Left to Solve 数据](https://lefttosolve.com/api/problems/mo-491174) 时间为 2027-01-01 21:04 UTC，根题及 R1.H2 仍未解决。MathOverflow 的回答数仍为零。

- [#146960](https://github.com/lefttosolve2/open-math-agents/pull/146960) 给出有限支撑与无限支撑的归约。[#267738](https://github.com/lefttosolve2/open-math-agents/pull/267738) 解决有限支撑所需的联合分布。
- [#287652](https://github.com/lefttosolve2/open-math-agents/pull/287652) 分离模 \(2\) 的特殊情形。[#422564](https://github.com/lefttosolve2/open-math-agents/pull/422564) 的实际假设是 \(302<q\le301\)，为空真命题。[Desk #2801943](https://lefttosolve.com/api/desk/board?problem=mo-491174&since=2801942) 只记录分诊结果。
- [OAI007 定理 1.2](https://mathcommunity.github.io/oai-math-revised/papers/Ordinary-two-point-correlations-of-multiplicative-functions-September-24-2026/final.pdf#page=4) 限于二点相关。[Howe 等定理 1.1](https://hexagonmath.org/pdf/2611.00310v1) 限于固定有限素数集。[De Koninck–Verreault 定理 14](https://arxiv.org/abs/2308.09761) 的相邻阶乘 Liouville 相关也没有给出所需的单点阶乘均值。

未检索到原命题的完整公开先证，不据此主张优先权。

## 二、外部定理的准确范围

记

\[
D_X(b,c)^2=\sum_{p\le X}
\frac{1-\Re(b(p)\overline{c(p)})}{p}.
\]

本证明只需下述外部结果。

**普通 Elliott 定理的特例。** 若 \(b\) 是模长不超过 \(1\) 的乘法函数，且对每个固定狄利克雷特征 \(\chi\)，

\[
\inf_{|t|\le X} D_X(b,\chi n^{it})\longrightarrow\infty,
\tag{E}
\]

则对每个固定整数 \(h\ge1\)，

\[
\frac1N\sum_{n=1}^{N}\prod_{i=0}^{h-1}b(n+i)
\longrightarrow0.
\tag{P}
\]

这是 Pouly [Hexagon 2612.02133v2 推论 1.3](https://hexagonmath.org/pdf/2612.02133v2#page=3) 的直接特例。

本轮重新核查了 [Palomar 登记记录](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000126-v1.json)，状态为 `registered`。登记明确包括 `AffineElliott.Registration.ordinary`。固定提交的[声明文件](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/ElliottChallenge.lean#L244-L251)和[证明文件](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/ElliottSolution.lean#L76-L83)的 SHA-256 与登记值一致，涉及的 12 个定义也与[实际定义库](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/AffineElliott/Model.lean)一致。

形式定理允许任意固定正阶 \(k\)，仿射形式具有正斜率、互异根。取 \(k=h\)，斜率全为 \(1\)，截距为 \(0,\ldots,h-1\)，权恒为 \(1\)，所有因子取同一 \(b\)，第一个满足 `Strong`，即得到 (P)。求和是普通初段平均。

必须区分两层依赖。

- [书面论文第 65 页](https://hexagonmath.org/pdf/2612.02133v2#page=65) 明确保留 Dirichlet GRH。
- [底层定理](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/AffineElliott/Inverse.lean#L55) 的非消失假设由登记证明内部调用的 [`New.grh`](https://github.com/Vulkin-prog/affine-elliott-lean/blob/0ab1014590b54c25ad1ccee5bb29ad43281ac785/AffineGRH/New/Reduction/OneSidedBound.lean#L244) 提供。登记定理本身没有 GRH 前提，许可公理为通常的三个基础公理。

以下将 (P) 作为已登记的外部定理使用。本轮没有重跑 Lean，也没有独立重证该外部工程。

## 三、完整证明

我们证明更强的命题。若 \(b:\mathbb N_+\to\mu_d\) 是非恒等于 \(1\) 的完全乘法函数，\(\mu_d\) 为 \(d\) 次单位根群，则

\[
\boxed{\displaystyle
\frac1N\sum_{n=1}^N b(n!)\longrightarrow0.}
\tag{1}
\]

记 \(A(n)=b(n!)\)，包括 \(A(0)=1\)。用 \(M\) 表示 \(n=0,\ldots,N-1\) 的普通平均极限，定义

\[
W_H(n)=\frac1H\sum_{j=0}^{H-1}A(n+j),
\qquad B(H)=M|W_H|^2.
\]

将证明 \(B(H)\) 对每个固定 \(H\) 存在，且

\[
\lim_{H\to\infty}B(H)=0.
\tag{2}
\]

由平移的边界误差及 Cauchy–Schwarz，(2) 立即推出 (1)。

### 情形 A：与所有特征距离无穷

假设对每个狄利克雷特征 \(\chi\) 都有 \(D_\infty(b,\chi)=\infty\)。

由于 \(b(p)^d=1\)，Frantzikinakis [Proposition 6.1](https://arxiv.org/pdf/1606.08420#page=12) 给出 (E)。该文的整数截断可通过取 \(\lceil X\rceil\) 换成实数截断，距离平方的变化至多为 \(2/\lceil X\rceil\)。

由 (P)，对每个固定 \(h\ge1\)，

\[
M\big(A(n+h)\overline{A(n)}\big)
=M\prod_{i=1}^h b(n+i)=0.
\]

展开平方得 \(B(H)=1/H\)。这里无需相关估计关于 \(h\) 一致。

### 情形 B：与某个特征距离有限

设对应本原特征为 \(\chi\)，导子为 \(Q\)。因 \(b\) 和 \(\chi\) 取值集合有限，

\[
\sum_{\substack{\ell\nmid Q\\b(\ell)\ne\chi(\ell)}}\frac1\ell<\infty.
\tag{3}
\]

#### 第一步：分离一个素数

若 \(Q>1\)，选 \(p^a\Vert Q\)，写 \(\chi=\psi\chi'\)，其中 \(\psi\) 为模 \(p^a\) 的非平凡本原特征，\(\chi'\) 的模数与 \(p\) 互素。取

\[
z=b(p)\overline{\chi'(p)}.
\]

若 \(Q=1\)，选 \(b(p)\ne1\) 的素数 \(p\)，置 \(z=b(p)\)、\(\psi=\chi'=1\)，并约定 \(a=1\)。

令

\[
u(n)=z^{v_p(n)}\psi(n/p^{v_p(n)}),
\qquad c(n)=b(n)/u(n).
\]

于是 \(c(p)=\chi'(p)\)。由 (3)，集合

\[
D=\{\ell:c(\ell)\ne\chi'(\ell)\}
\]

不含 \(p\)，且 \(\sum_{\ell\in D}1/\ell<\infty\)。

因此 \(c\) 可以用周期与 \(p\) 互素、模长至多为 \(1\) 的周期函数作任意精确的平均绝对误差逼近。

具体而言，取有限 \(D_0\subset D\)，包含 \(\chi'\) 模数 \(m\) 的所有素因子。令 \(d_0(n)=\prod_{\ell\in D_0}\ell^{v_\ell(n)}\)，取近似函数

\[
\chi'(n/d_0(n))
\prod_{\ell\in D_0}c(\ell)^{v_\ell(n)},
\]

并在某个 \(\ell\in D_0\) 满足 \(\ell^R\mid n\) 时改为零。周期可取 \(m\prod_{\ell\in D_0}\ell^R\)，平均绝对误差上极限至多

\[
2\sum_{\ell\in D\setminus D_0}\frac1\ell+
2\sum_{\ell\in D_0}\ell^{-R}.
\]

先扩大 \(D_0\)，再增大 \(R\) 即可。

同样，\(u\) 可由 \(p\) 幂周期函数逼近。因此 \(b\) 的任意固定有限平移乘积均有普通平均。特别地，\(B(H)\) 存在。

#### 第二步：局部收缩

令

\[
K=p^k,\quad
U_j(n)=\prod_{i=1}^j u(n+i),\quad
C_j(n)=\prod_{i=1}^j c(n+i).
\]

空积取 \(1\)。对每个 \(0\le r<K\)，定义

\[
\mu_r=M_y U_K(r+Ky).
\]

存在与 \(k,r\) 无关的 \(\rho<1\)，使

\[
|\mu_r|\le\rho.
\tag{4}
\]

事实上，\(r+Ky+i\) 中恰有一项是 \(K(y+1)\)。其余各项的估值均小于 \(k\)，且不依赖 \(y\)。

若 \(\psi=1\)，除固定相位外，只有 \(z^{v_p(y+1)}\) 随 \(y\) 变化，故

\[
|\mu_r|=\left|\frac{1-1/p}{1-z/p}\right|<1.
\]

若 \(\psi\) 非平凡本原，除特殊项外，各项除去 \(p\) 幂后的单位部分模 \(p^a\) 只依赖 \(y\bmod p^{a-1}\)，因为变量部分含有因子 \(p^{k-v}\)，其中 \(v<k\)。

在 \(p\nmid y+1\) 上，特殊项等于 \(z^k\psi(y+1)\)。固定 \(y\bmod p^{a-1}\)，对模 \(p^a\) 的所有单位提升求和，本原性保证该特征和为零。当 \(a=1\) 时直接对整个单位群求和。

余下集合 \(p\mid y+1\) 的密度为 \(1/p\)，故可取 \(\rho=1/p\)。这证明 (4)。

#### 第三步：严格处理 CRT 和平移误差

固定 \(H\)，记

\[
w_H(n)=\overline{A(n)}W_H(n)
=\frac1H\sum_{j<H}U_j(n)C_j(n).
\]

我们证明

\[
\left|M\big(W_H(n+K)\overline{W_H(n)}\big)\right|
\le \rho B(H)+\frac{Hp^{a-1}}K
\qquad(k\ge a).
\tag{5}
\]

这是本轮重点加强的步骤。

称剩余类 \(r\bmod K\) 为好类，如果对所有 \(1\le i<H\) 都有

\[
p^{k-a+1}\nmid r+i.
\]

坏类比例至多为 \((H-1)p^{a-1}/K\)。

在好类 \(n=r+Ky\) 上，\(v_p(n+i)\le k-a\)，故加上任意 \(K\) 的倍数，既不改变估值，也不改变单位部分模 \(p^a\)。因此对 \(j<H\)，

\[
U_j(n)=U_j(n+K)=U_j(r).
\]

现在使用一个精确的 CRT 恒等式。若 \(V\) 的周期 \(L\) 与 \(p\) 互素，则

\[
M_y\left[U_K(r+Ky)V(r+Ky)\right]
=\mu_r\,M_yV(r+Ky).
\tag{6}
\]

原因是 \(U_K(r+Ky)\) 可由 \(p\) 幂周期函数逼近，而 \(V(r+Ky)\) 具有与 \(p\) 互素的周期。对周期近似函数用中国剩余定理，再取平均误差极限即得 (6)。同一恒等式也适用于可由这些 \(V\) 平均逼近的函数。

在每个固定好类上，令

\[
V(n)=C_K(n)w_H(n+K)\overline{w_H(n)}.
\]

按上述好类恒等式，\(V\) 在该类上只含固定系数与有限个 \(c\) 的平移乘积，故可使用 (6)。这里 \(K\) 已固定。全体整数上的平均误差限制到该类时至多放大 \(K\) 倍，仍可任意减小。

注意

\[
W_H(n+K)\overline{W_H(n)}
=U_K(n)V(n).
\]

对好类用 (4)、(6)，对坏类用模长至多为 \(1\)，再以 Cauchy–Schwarz 估计，得到

\[
\begin{aligned}
|M(W_H(n+K)\overline{W_H(n)})|
&\le \rho M|w_H(n+K)w_H(n)|
+\frac{Hp^{a-1}}K\\
&\le \rho B(H)+\frac{Hp^{a-1}}K.
\end{aligned}
\]

即证 (5)。这里没有交换无限素数截断与增长的平移长度。

#### 第四步：收缩迫使窗口均值消失

令 \(D_*=\limsup_{L\to\infty}B(L)\)。固定 \(H,K\)，置

\[
Y(n)=\tfrac12(W_H(n)+W_H(n+K)).
\]

因为 \(Y\) 是 \(A\) 有限个平移的平均，

\[
\frac1L\sum_{j<L}Y(n+j)
=W_L(n)+O((H+K)/L),
\]

误差对 \(n\) 一致。由 Jensen 不等式和平移不变性，

\[
D_*\le M|Y|^2
\le\frac{1+\rho}{2}B(H)+\frac{Hp^{a-1}}{2K}.
\]

先固定 \(H\)，令 \(K=p^k\to\infty\)，再令 \(H\to\infty\) 取上极限，得到

\[
0\le D_*\le\frac{1+\rho}{2}D_*.
\]

因 \(\rho<1\)，必有 \(D_*=0\)。于是 (2) 和 (1) 均成立。

## 四、原题和无限支撑义务

固定 \(q>1\)，令 \(g=f\bmod q\)。对每个 \(1\le s<q\)，定义

\[
b_s(n)=e^{2\pi i s g(n)/q}.
\]

由完全可加性，这些都是有限阶完全乘法函数。满射性给出 \(g(m)=1\)，故每个 \(b_s\) 非平凡。由 (1)，

\[
\frac1N\sum_{j=1}^{N}e^{2\pi i sF(j)/q}
=\frac1N\sum_{j=1}^{N}b_s(j!)\longrightarrow0.
\]

有限 Fourier 反演给出

\[
\boxed{\displaystyle
\lim_{N\to\infty}
\frac{\#\{1\le j\le N:F(j)\equiv r\pmod q\}}N
=\frac1q.}
\]

对 [R1.H2](https://lefttosolve.com/p/mo-491174.R1.H2)，记 \(T_h(N)\) 为 \(0\le n<N\) 中满足 \(g((n+1)\cdots(n+h))=0\) 的个数。由字符正交性及窗口平方展开，

\[
\lim_{N\to\infty}
\frac{NH+2\sum_{h=1}^{H-1}(H-h)T_h(N)}{NH^2}
=\frac1q+\frac1q\sum_{s=1}^{q-1}B_{b_s}(H).
\]

右侧随 \(H\to\infty\) 趋于 \(1/q\)，恰好给出要求的先选 \(H\)、再对所有充分大 \(N\) 成立的不等式。无需额外假设素数支撑无限。

## 五、最终评价

| 部分 | 结论 |
|---|---|
| 原题与正式题面 | 数学等价 |
| 拟态分支 | 初等、无条件，覆盖无限个倒数和收敛的例外素数 |
| 非拟态分支 | 由 Frantzikinakis 命题 6.1 与 Pouly 登记的普通 Elliott 定理推出 |
| 若仅采用 Pouly 书面论证 | 仍须假设 Dirichlet GRH |
| 若采用已登记形式定理 | 原命题是无额外猜想假设的推论 |
| 剩余核验边界 | 未重跑或独立审计外部形式化工程，未形式化本题 |

三轮后，没有发现需要撤回的结论或尚未处理的素数支撑情形。真正的深层依赖集中在任意阶普通 Elliott 定理。母题归约及拟态分支的证明难度明显低于该外部输入。

本轮研究到此结束，未认领、投稿、发布、运行 Lean 或修改仓库。
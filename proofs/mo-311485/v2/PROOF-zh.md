# 多项式倒数级数的超越性与代数独立性

[原问题](https://mathoverflow.net/questions/311485) · [Left to Solve](https://lefttosolve.com/p/mo-311485) · [英文证明](paper.pdf) · [Lean 定理](Results.lean) · [复验说明](README.md#verification)

设 $f\in\mathbb Z[X]$ 不可约，次数至少为 2。它没有有理根，以下各和绝对收敛。记

$$
 S_+(f)=\sum_{k\ge1}\frac1{f(k)},\qquad
 S_-(f)=\sum_{k\ge1}\frac1{f(-k)},\qquad
 B(f)=\sum_{k\in\mathbb Z}\frac1{f(k)},\qquad K=\mathbb Q(\pi).
$$

原题问的是 **$S_+(f)$ 是否总无理**。这里证明了一般双边和的超越性，以及若干整族单边和的代数独立性。一般的正向问题仍有缺口。

## 从三个数看出区别

写 $S_d=S_+(X^2-d)$。第一版用倍角公式证明，$S_2,S_8$ 中至少一个无理。现在可以把三个数逐个说清楚。

| 观察对象 | 已证明的结论 |
| --- | --- |
| $S_2,S_3,S_8$ 中任意一个 | 都在 $K$ 上超越。因此都无理，甚至不能由 $\pi$ 和有理数经过有限次四则运算和解代数方程得到。 |
| $S_2$ 与 $S_3$ | 在 $K$ 上代数独立。任何非零二元多项式 $P\in K[X,Y]$ 都满足 $P(S_2,S_3)\ne0$。 |
| $S_2$ 与 $S_8$ | 在 $K$ 上有代数关系。令 $R(d)=1-2dS_d$，则 $R(2)R(8)=R(2)^2-2\pi^2$。 |

区别来自平方类。$2\cdot8=4^2$，而 $2\cdot3$ 不是平方数。对任意一族非平方整数 $d_j$，包括负数，都有精确判据

$$
 (S_{d_j})_j\ \text{在 }K\text{ 上代数独立}
 \iff \forall j\ne k,\quad d_jd_k\ \text{不是整数的平方}.
$$

在 $1\le d\le N$ 中，恰有 $N-\lfloor\sqrt N\rfloor$ 个参数同时满足 $X^2-d$ 不可约和 $S_d$ 在 $K$ 上超越。这一比例趋于 1。完全平方数会导致分母在正整数处为零，已由不可约性排除。

## 最强的显式例子

令 $m$ 遍历正整数，$p$ 遍历所有大于 1 的无平方因子整数，$\varepsilon$ 同时取 $1$ 和 $-1$。则

$$
 \pi,\qquad
 \left(\sum_{k=1}^{\infty}\frac1{k^{2m}-\varepsilon p}\right)_{m,p,\varepsilon}
$$

**整族在 $\mathbb Q$ 上代数独立。** 任取有限个不同三元组，将对应级数与 $\pi$ 一起代入一个变量数匹配的非零有理系数多项式，结果都不为零。比如以下五个数可以同时选取

$$
 \pi,\quad\sum_{k\ge1}\frac1{k^4-2},\quad
 \sum_{k\ge1}\frac1{k^4+2},\quad
 \sum_{k\ge1}\frac1{k^4-6},\quad
 \sum_{k\ge1}\frac1{k^{12}-2}.
$$

[Lean 中的 `five_numbers` 定理](Results.lean)单独核验了这个例子。这里每一项都只在正整数 $k$ 上求和。$\varepsilon$ 控制常数项的符号。它与 $S_+$、$S_-$ 所标记的求和方向是两个不同的问题。每个分母多项式在 $p$ 的任一素因子处满足 Eisenstein 判据。这里允许 $2$ 和 $6$ 这样有共同素因子的参数。

## 哪些多项式可以直接回答原题

**双边和。** 对每个满足原假设的 $f$，$B(f)$ 都在 $K$ 上超越。由

$$
 B(f)=S_+(f)+S_-(f)+1/f(0)
$$

可知两侧中至少有一侧在 $K$ 上超越。若存在整数 $a$，使所有整数 $t$ 都满足 $f(a-t)=f(t)$，那么 $f(-k)=f(a+k)$，两侧只相差有限个有理项。因此正向和本身在 $K$ 上超越。这包括所有首一不可约二次式、所有满足 $A\mid B$ 的不可约二次式 $AX^2+BX+C$，以及所有次数至少为 2 的不可约 $g(X^2)$。对称中心 $a/2$ 可以是半整数。

**一般二次式。** 令 $\Delta_j=B_j^2-4A_jC_j$。一族不可约二次式的双边和在 $K$ 上代数独立，当且仅当任意不同下标对应的 $\Delta_j\Delta_k$ 都不是平方数。若每个 $A_j\mid B_j$，此判据同样适用于全体正向和。若没有整除条件且判别式的平方类两两不同，可以对每个多项式选择一个方向，使所有选出的级数连同 $\pi$ 在 $\mathbb Q$ 上代数独立。这个存在性结论允许无穷多个下标。

**更高次数。** 一族不可约多项式的次数若为互不相同的素数，双边和在 $K$ 上代数独立，也可同时选方向。若 $g_j$ 的次数为互不相同的素数且每个 $g_j(X^2)$ 不可约，则 $S_+(g_j(X^2))$ 整族在 $K$ 上代数独立。

## OpenAI 的两个定理用在何处

[第 382 组的形式化范围](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md)涵盖算术张量几何、周期与超越性。本文实际调用其中两个复数域定理，局部证明用的是部分分式、导子、极点和伽罗瓦作用。没有另行假定一个张量复杂度下界。

1. [复 Schanuel 定理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean)给出一组有理线性无关的复数连同其指数所生成域的超越次数下界。它给出单个 $S_d$ 的短证明。
2. [指数与导子的偏差定理](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean)说，对任意加法映射 $h:\mathbb C\to\mathbb C$，存在一个 $\mathbb Q$-导子 $\delta$，处处满足

$$
 \delta(u)-\frac{\delta(e^u)}{e^u}=h(u).
$$

导子满足乘法法则，这里不要求连续。令 $\tau=2\pi i$、$E(z)=\exp(\tau z)$，取有理线性泛函 $b:\mathbb C\to\mathbb Q$ 使 $b(1)=0$，再令 $h(u)=-b(u/\tau)$。代入 $\tau$ 得 $\delta(\tau)=0$，因此 $\delta$ 消去 $\pi$，也消去所有在 $K$ 上代数的数。对代数数 $z$ 有

$$
 \delta(E(z))=b(z)E(z).
$$

下文正是用 $b$ 决定让哪些指数保持不动。

## 证明的主线

### 一、把双边和写成有限项

设 $Z$ 为 $f$ 的复根集合，$w_z=1/f'(z)$。由不可约性和特征零，各根都是单根。部分分式展开并比较无穷远处的系数得到 $\sum_z w_z=0$。于是可以在每个正向内和中减去 $1/k$，使其绝对收敛

$$
 S_+(f)=\sum_{z\in Z} w_z\sum_{k\ge1}\left(\frac1{k-z}-\frac1k\right).
$$

配对 $k,-k$ 并补上零项，余切的部分分式展开给出

$$
 B(f)=\sum_{z\in Z}G_z,\qquad
 G_z=-\pi w_z\cot(\pi z),\qquad
 (1-E(z))G_z=-\frac{\pi w_z}{i}(E(z)+1).
$$

对 $x^2=d$，这化为 $R(d)=\pi x\cot(\pi x)$。由 $E(x)=1-2/(1+i\cot(\pi x))$，在 $K$ 的代数闭包上，$S_d$ 与 $E(x)$ 生成同一个域。若 $S_d$ 在 $K$ 上代数，则 $\tau,\tau x,1,E(x)$ 生成的域在 $\mathbb Q$ 上的超越次数至多为 1。可是 $\tau,\tau x$ 有理线性无关，Schanuel 定理给出下界 2。

### 二、为什么极点不能抵消

固定一个根 $\alpha$。选 $b(1)=0$、$b(\alpha)=1$，这利用了 $\alpha\notin\mathbb Q$。导子的有理特征值空间 $V_q=\{x:\delta x=qx\}$ 的有限和构成直和环 $A$，因为 $V_qV_r\subseteq V_{q+r}$。在这个环上定义

$$
 T\left(\sum_q x_q\right)=\sum_q x_q\exp(-q\tau\alpha),\qquad x_q\in V_q.
$$

这是到 $\mathbb C$ 的环同态，保持 $K$ 上的代数数不变，把 $E(z)$ 送到 $E(z-b(z)\alpha)$。特别地，$1-E(\alpha)$ 被送到零。只在 $T$ 不消去分母时取商。称能表示为这种商的数为正则值。若 $u,ux\in A$ 且 $T(u)=0$，那么正则的 $x$ 必满足 $T(ux)=0$，这由交叉相乘立即得到。

哪些 $G_z$ 的分母被消去？恰在 $z=r\alpha+n$，其中 $r=b(z)\in\mathbb Q$、$n\in\mathbb Z$。因为 $z$ 不是有理数，$r\ne0$。不可约性使仿射映射 $g(X)=rX+n$ 置换全部根。若 $r\ne1$，固定点 $c=n/(1-r)$ 为有理数，不是根。将 $g(v)-c=r(v-c)$ 对所有根 $v$ 连乘便得到 $r^{\deg f}=1$，故总有 $r=\pm1$。

于是 $f(g(X))=f(X)$。求导得 $w_z=rw_\alpha$，余切的周期性和奇性又给出 $\cot(\pi z)=r\cot(\pi\alpha)$。**这些原始求和项全部等于 $G_\alpha$。** 若这样的根有 $M$ 个，则 $M\ge1$，且

$$
 T((1-E(\alpha))M G_\alpha)=-2M\pi w_\alpha/i\ne0.
$$

所以 $M G_\alpha$ 不是正则值。其他各项都是正则值，相加以后仍不能成为正则值。这证明了 $B(f)$ 在 $K$ 上超越。更强的是，$\delta(B(f))\ne0$，因为任何被 $\delta$ 消去的数都在 $V_0$ 中。

### 三、如何证明一整族数代数独立

在任意有限子族中，若对一个目标多项式能选出一个根 $\alpha$，使有理线性泛函 $b$ 在 $\alpha$ 取 1，在 1 和其余多项式的所有根上取 0，那么 $\delta$ 消去所有其余双边和，却不消去目标双边和。若目标双边和代数依赖于其余值，对最小多项式施加 $\delta$ 就与特征零下的可分性矛盾。逐次去掉这样的目标，即得代数独立性。

- **平方类方向。** 若 $x_j^2=d_j$ 且 $d_jd_k$ 非平方，可以选一个自同构 $\sigma$ 将 $x_jx_k$ 送到其相反数。若 $\sigma x_j=e x_j$，则 $\sigma x_k=-e x_k$。把现有泛函 $b$ 换为 $(b+e\,b\circ\sigma)/2$，就能消去 $x_k$、保留 $x_j$，此前消去的平方根仍为零。
- **判据反向。** 若 $de=c^2$，取 $x^2=d$、$y=c/x$。此时 $y^2=e$ 且 $E(y)^d=E(x)^c$。于是 $S_e$ 在 $K(S_d)$ 上代数。若 $d<0$，先取倒数即可。
- **判别式。** 二次式的根 $z$ 满足 $(2Az+B)^2=\Delta$，且 $E(z)^{2A}=E(2Az+B)$。因此 $B(f)$ 在 $K(S_\Delta)$ 上代数。由双边和的超越性和代数闭包的交换性，$S_\Delta$ 也在 $K(B(f))$ 上代数。对每个下标作这样的替换保持代数独立性。
- **素数次数。** 取有限族中最大次数 $q$。逐个添加所有较低次数多项式的根，每步扩张次数都小于 $q$。合成域的次数不被 $q$ 整除，故不能包含目标根。在 $g_j(X^2)$ 的情形先添加根的平方，再开平方即可。
- **同时选方向。** 从独立的双边和出发，保留其他坐标，把某一个坐标换成正向或负向和。由双边分解式，两侧中至少一侧仍在其他坐标生成的域上超越。任意有限组坐标都能依次替换。无限族的选择则由布尔值乘积空间的紧致性保证。

### 四、为什么可以同时取所有偶次、无平方因子参数和两种符号

固定有限子族里最大的 $m$，目标参数为 $p$，取正实根 $a=p^{1/(2m)}$。$m=1$ 已由带符号无平方因子整数的平方类判据解决。以下假设 $m>1$。

记 $\kappa$ 为复共轭。对 $\overline{\mathbb Q}$ 的任意有理自同构 $\sigma$，考虑

$$
 \Omega_\sigma=\sigma^{-1}\kappa\sigma\kappa.
$$

它固定所有单位根和所有有理数的平方根。若 $x^{2j}$ 是非零整数，就有 $\Omega_\sigma(x)=v_x x$ 且 $v_x^j=1$。这些乘数都被每个 $\Omega_\rho$ 固定。

1. 对任意非零实根 $c$，若 $X^{2m}-c^{2m}$ 是不可约整系数二项式，可取 $\sigma c=\zeta c$，其中 $\zeta$ 是本原 $2m$ 次单位根。由 $\sigma(v_c)=\zeta^{-2}$，乘数 $v_c$ 的阶恰为 $m$。取 $c=a$ 即可区分所有较低偶次的根以及常数 1。
2. 若 $x^{2m}=\pm q$ 且 $q\ne p$，令 $b=q^{1/(2m)}$。由两数无平方因子且不相等，存在素数 $\ell$ 只整除 $p,q$ 之一。若 $\ell\mid p$，取 $c=ab^{2m-1}$，则 $X^{2m}-p q^{2m-1}$ 在 $\ell$ 处满足 Eisenstein 判据。若 $\ell\mid q$ 则交换两者，取 $c=ba^{2m-1}$。选择使 $v_c$ 的阶为 $m$ 的 $\sigma$。若 $v_a=v_b$，则 $v_c=v_a^{2m}=1$，矛盾。因为 $b/x$ 是单位根，$v_b=v_x$，于是 $v_a\ne v_x$。
3. 对每个要消去的根 $x$，选出能区分它和 $a$ 的 $\sigma$，施加有理线性算子 $D_x(t)=\Omega_\sigma(t)-v_x t$。各乘数被全部交换子固定，所以这些算子的复合 $T$ 消去所有竞争项和 1，且 $T(a)\ne0$。
4. 同一 $(m,p)$ 下的两种符号还需单独区分。取目标根 $y$ 等于 $a$ 或某个单位根乘 $a$，设 $F(t)=T(t)/T(y)$。因为 $\gcd(2m+1,4m)=1$，存在一个分圆自同构的延拓 $\rho$，在 $4m$ 次单位根上按 $2m+1$ 次幂作用。反号根 $x$ 满足 $(x/y)^{2m}=-1$，因此 $F(x)=x/y$ 被 $\rho$ 送到其相反数。于是 $F+\rho\circ F$ 消去反号根，在 $y$ 上取 2。

最后接上一个将 2 映到 1 的有理线性泛函，延拓到 $\mathbb C$。这样构造的 $b$ 满足第三节所需的分离条件。由偶性，双边和与两倍正向和只差一个有理数。再在偏差定理中取 $h(u)=u$ 得到 $\delta(\tau)=\tau\ne0$，从而 $\pi$ 超越。利用域塔即可把 $\pi$ 也放进同一代数独立族。

## 文献、核验和未解决的部分

[Kh. Hessami Pilehrood 与 T. Hessami Pilehrood 的 2007 年论文](https://www.impan.pl/shop/en/publication/transaction/download/product/82442)第 5 节的 (S1) 和 (S4) 讨论了 Schanuel 条件下反射对称单边和与双边和的二择结论。本文对不可约分母给出极点不能抵消的论证，并研究代数独立族。本文不主张结果的发表优先权。

[上游核验与证明项](https://math.mit.edu/~drew/schanuel/)由 MIT 的 Andrew Sutherland 公开。本地走的是分批内核复验路径，复用了固定版本的 Mathlib。整个上游源码库未在本机从零构建。[公理检查](Audit.lean)与[核验记录](verification.txt)列出了具体结论和工具版本。

对于 $f(X)=X^3-2$，能推出两侧至少一个超越，仍不能确定正向和的无理性。一般非对称情形需要进一步控制两侧之差。原帖的平移互素推广也未在此解决。


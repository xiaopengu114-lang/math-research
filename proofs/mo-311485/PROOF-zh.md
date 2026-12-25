# MO 311485 · 一对二次多项式中至少一个给出无理和

[Left to Solve 题面](https://lefttosolve.com/p/mo-311485) · [MathOverflow 原帖](https://mathoverflow.net/questions/311485) · [Lean 源码](MO311485.lean) · [检查记录](verification.txt)

原题问，对每个次数至少为二的不可约整系数多项式 $f$，下式是否总为无理数？

$$S(f)=\sum_{n=1}^{\infty}\frac1{f(n)}.$$

**部分结果。** 写 $S_d=S(X^2-d)$。对每个非平方整数 $d$，$S_d$ 与 $S_{4d}$ 中至少一个无理。因而存在任意大的正整数 $d$，使 $X^2-d$ 不可约且 $S_d$ 无理。两条结论均已用 Lean 验证，无需超越数猜想。取 $d=2$，可知 $S_2$ 与 $S_8$ 至少有一个无理。这条证明没有判定哪一个。

## 1　为什么要将参数乘以四

取 $z\in\mathbb C$ 满足 $z^2=d$。若 $4d$ 为平方，则其平方根是偶数，推出 $d$ 为平方，矛盾。故 $z,2z$ 都不在整数点，两个二次式也都不可约。余切部分分式展开给出

$$
R(d):=1-2dS_d=\pi z\cot(\pi z).
$$

倍角公式把参数 $d$ 换为 $4d$。记 $x=\pi z$，有

$$
(x\cot x)(2x\cot 2x)=(x\cot x)^2-x^2.
$$

因此

$$
\pi^2=\frac{R(d)^2-R(d)R(4d)}{d}.
$$

两和若均为有理数，右端为有理数，与 $\pi^2$ 无理矛盾。这个论证也适用于负的 $d$。对任意自然数 $N$，取 $d=2(N+1)^2$。两个候选参数均大于 $N$，其中至少一个满足要求。对应 Lean 定理为 `R_cot`、`doubling`、`pair`、`two_or_eight`、`arbitrarily_large`。

## 2　为什么 $\pi^2$ 无理

这里只用 $\pi$ 无理并不足够。文件把 [Mathlib 中 Bhavik Mehta 形式化的 Cartwright 积分证明](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Real/Pi/Irrational.lean)改写成对平方变量的递推。令 $\theta=\pi/2$，

$$J_n=\int_{-1}^{1}(1-x^2)^n\cos(\theta x)\,dx,\qquad 0<J_n\le2.$$

分部积分与归纳给出 $\theta^{2n+1}J_n=n!P_n(\theta^2)$，其中

$$P_0=2,\quad P_1=4,\quad P_{n+2}=2(2n+3)P_{n+1}-4XP_n.$$

各 $P_n$ 是次数至多 $n$ 的整系数多项式。若 $\theta^2=a/b$，其中 $a,b$ 为正整数，则

$$0<b^nP_n(a/b)=\frac{\theta a^nJ_n}{n!}\le\frac{2\theta a^n}{n!}\longrightarrow 0.$$

左边的正整数不可能趋于零。这证明了 $\theta^2$ 的无理性，从而也证明了 $\pi^2$ 的无理性。

## 3　计数推论（纸笔证明，未形式化）

记 $A(X)$ 为 $1\le d\le X$ 中非平方且 $S_d$ 无理的整数个数。则

$$\liminf_{X\to\infty} A(X)/X\ \ge\ 1/5.$$

对正整数 $m$，令 $e(m)$ 为使 $4^e\mid m$ 的最大非负整数 $e$。只选 $d\le X/4$ 且 $e(d)$ 为偶数的非平方数，组成 $\{d,4d\}$。每对的左端指数为偶数，右端为奇数，又因乘四是单射，所有对互不相交。每对至少贡献一个合格参数。剔除平方数前，对数为

$$
\sum_{j\ge0}\left(\left\lfloor\frac X{4^{2j+1}}\right\rfloor-
\left\lfloor\frac X{4^{2j+2}}\right\rfloor\right)=\frac X5+O(\log X).
$$

这是因为只有 $O(\log X)$ 个非零项，去掉取整后的系数之和为 $(1/4-1/16)/(1-1/16)=1/5$，截去的几何尾项有界。剔除平方数至多损失 $\lfloor\sqrt{X/4}\rfloor$ 对，故 $A(X)\ge X/5-O(\sqrt X)$。

## 4　一般多项式的归约（Lean 已验证）

设 $f$ 如原题，$z$ 遍历其复根。零特征上的可分性保证各根为单根，不可约性排除整数根。拉格朗日插值给出权重 $w_z=1/f'(z)$，且 $\sum_z w_z=0$。因此

$$
S(f)=\sum_z w_z\sum_{n=1}^\infty
\left(\frac1{n-z}-\frac1n\right).
$$

减去 $1/n$ 后，每个内层序列都是 $O_z(n^{-2})$，避免了分开求和产生的发散。Lean 中的 `exact_reduction` 证明原题与这个复数表达式对每个合格的 $f$ 都不取有理值等价。这个表达式的普遍无理性仍待证明。

再将正、负指标配对，余切展开给出

$$
B(f)=-\pi\sum_z w_z\cot(\pi z)
=S(f)+\sum_{n\ge1}\frac1{f(-n)}+\frac1{f(0)}.
$$

若存在整数 $a$ 使 $f(a-m)=f(m)$ 对所有整数 $m$ 成立，则 $f(-n)=f(n+a)$。两个单边和只相差有限个有理项，故 $B(f)-2S(f)\in\mathbb Q$。这就得到 `reflection_iff`。对于缺少这种反射对称性的多项式，如 $X^3-2$，双边和的无理性无法单独判定原来的单边和。

## 5　单个二次式还缺什么

`outside_field` 给出一个有前提的 Lean 定理。若复数子域 $K$ 包含 $\pi,i,z$，$z^2=d$ 且 $d$ 为非平方整数，则

$$e^{2\pi i z}\notin K\quad\Longrightarrow\quad S_d\notin K.$$

确实，若 $S_d\in K$，则 $t=i\cot(\pi z)+1\in K$。令 $E=e^{2\pi iz}$，有 $t(1-E)=2$，从而 $E=1-2/t\in K$。取 $K=\overline{\mathbb Q}(\pi)$ 时，只需另证该指数不在此域中。文件未引入这一前提作为公理，第 1 节的配对定理完全独立于它。

**署名与许可**　xiaopengu114-lang 与 OpenAI Codex。积分部分改编自上述 Mathlib 文件，保留原署名，参见 [Apache 2.0](LICENSE)。本稿记录可复核的部分结果，不主张首创或平台验收。

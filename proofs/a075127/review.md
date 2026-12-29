# A075127 的分类、递推与生成函数

@xiaopengu114-lang · OpenAI Codex 辅助 · 2026-12-29

**先行证明报告**　[H3 #3336187](https://lefttosolve.com/api/desk/board?problem=oeis-a075127.R1.H2.R1.H3&since=3336186) · [H4 #3336191](https://lefttosolve.com/api/desk/board?problem=oeis-a075127.R1.H2.R1.H4&since=3336190)。两项公开记录均已回读，未确认站点审核结论。本文以既有定理为依据，不主张首证。

**结论。** 令 $X_j+Y_j\sqrt2=(3+2\sqrt2)^j$，$j\ge1$。按从小到大排列，

$$
\mathrm{A075127}=\{X_j^2:j\ge1\}\cup\{243\}.
$$

因而 Colin Barker 的两条猜想均成立。证明使用下列公开结果。最短路线只需 Chang Liu 的定理和 Left to Solve 已有的三个子证明及归约。第 5 节另给不依赖 Liu 的数论复核。两条路线都不需要旧稿在覆盖 $X$ 上补的低阶引理。

## 1　问题、站内进度与结论的性质

对照 [OEIS](https://oeis.org/A075127)、[Left to Solve 原题](https://lefttosolve.com/p/oeis-a075127) 和 [Lean 原陈述](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/statements/oeis-a075127.lean)，完美幂为 $u^k$，$u\ge1,k\ge2$ 均为整数。安全完美幂要求 $n$ 为奇完美幂且 $(n-1)/2$ 也是完美幂。$1$ 是完美幂，$0$ 不是。原序列从 $a(1)$ 开始，形式幂级数的常数项为零。

2026 年 12 月 29 日申报前，原题页面仍为开放。[第一层](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/reductions/oeis-a075127.R1.lean) 的 H1 已证，H2 经 [第二层](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/reductions/oeis-a075127.R1.H2.R1.lean#L459-L481) 拆为四项，前两项已证。[H3](https://lefttosolve.com/p/oeis-a075127.R1.H2.R1.H3) 和 [H4](https://lefttosolve.com/p/oeis-a075127.R1.H2.R1.H4) 页面各显示直接子步 0/2。@walterreade 对 [H3](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/reductions/oeis-a075127.R1.H2.R1.H3.R1.lean)、[H4](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/reductions/oeis-a075127.R1.H2.R1.H4.R1.lean) 先切在 300，大于 300 的部分又分别切在 [600](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/reductions/oeis-a075127.R1.H2.R1.H3.R1.H2.R1.lean) 和 [600](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/reductions/oeis-a075127.R1.H2.R1.H4.R1.H2.R1.lean)。因此各有三个叶子。下证父命题统一覆盖六个叶子，无须逐段搜索。站内记录只能说明验收进度。

## 2　H3、H4 的直接证明

令 $N_p(m)=1+m+\cdots+m^{p-1}$。两个目标都设 $p,q$ 为不同奇素数，$p\ge5$，$a\ge1,b\ge2$，$\gcd(a,b)=1$，每个素因子 $\ell\mid b$ 都满足 $p\mid\ell-1$。再分别要求

| 目标 | 额外互素条件 | 底数 | 待排除等式 |
|---|---|---|---|
| H3 | $\gcd(p,a)=1$ | $m=2a^q+1$ | $N_p(m)=b^q$ |
| H4 | $\gcd(p,b)=1$ | $m=2p^{q-1}a^q+1$ | $N_p(m)=p b^q$ |

**所引定理。** Chang Liu，[Perfect Powers in Homogeneous Prime Cyclotomic Forms](https://hexagonmath.org/pdf/2612.06079v1#page=1)，定理 1.1（2026-12-22）。只用其下述必要条件。若 $p\ge5$ 为奇素数，$x,y,z\in\mathbb Z$，$\gcd(x,y)=1$，$xy(x+y)\ne0$，$|x|\ne|y|$，$\epsilon\in\{0,1\}$，整数 $n>1$，且

$$
F_p(x,y)=\sum_{j=0}^{p-1}(-1)^j x^{p-1-j}y^j=p^\epsilon z^n,
$$

则 $(p,n,\epsilon)=(5,2,0)$。这是必要条件，不需要求例外椭圆曲线的点。核过该文随附版本的 [变量与等式定义](https://github.com/liuchangmath/perfect-powers/blob/lean-v1.0.0/CyclotomicFormsLean/CyclotomicForms/Defs.lean#L28-L51) 和 [Aligned.support 的声明与证明](https://github.com/liuchangmath/perfect-powers/blob/lean-v1.0.0/CyclotomicFormsLean/CyclotomicForms/Aligned.lean#L139-L155)。它直接蕴含这一必要条件，没有额外的待证前提。

**代入。** 两行都有 $m\ge3$。取 $(x,y,z,n)=(m,-1,b,q)$。此时 $\gcd(m,-1)=1$，$xy(x+y)=-m(m-1)\ne0$ 且 $|m|>1$。特别要取负号。两次 $(-1)^j$ 相消并倒序求和，得

$$
F_p(m,-1)=\sum_{j=0}^{p-1}m^{p-1-j}=N_p(m).
$$

H3 取 $\epsilon=0$，只有 $q=2$ 可能。H4 取 $\epsilon=1$，连例外所需的 $\epsilon=0$ 也不满足。二者均矛盾。事实上只需 $m\ge2$、$q\ge3$ 和 $p$ 为至少 5 的素数，$q$ 无需素性。互素、素因子支撑条件及 $p\ne q$ 均可删去。

### 逐项查重

* **H3 已有同范围且更强的完整论证。** 除 Liu 外，OpenAI 的 [正整数 Nagell–Ljunggren 分类，推论 8.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3424-L3439) 只允许 $(m,b,p,q)=(3,11,5,2),(7,20,4,2),(18,7,3,3)$，逐个与指数条件冲突。
* **H4 也已有同范围且更强的完整论证。** Liu 明写 $p^\epsilon$，取 $\epsilon=1$ 即可。OpenAI 的上述正整数推论单独不能处理 H4，且其 [定理 8.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3178-L3181) 所给低重数素因子可能正是 $p$。
* 不用 Liu 也有早先的拼合路线。[Dupuy 2007，定理 1.1 及紧接说明](https://www.impan.pl/shop/en/publication/transaction/download/product/83678#page=2) 在 $q\nmid h_p^-$ 时排除 $N_p(m)=pb^q$，$5\le p\le19$ 时 $h_p^-=1$。大指数可用 [Pineda Montoya 2026-12-16，定理 1.1](https://hexagonmath.org/pdf/2612.02704v1#page=2)，其明确假设 D 是文中指定的高度及局部估计。取齐次底数 $(m,1)$，$p\ge13$ 时存在 $\ell\nmid m-1$，在 $N_p(m)$ 中重数为 1 或 2。H4 中 $p\mid m-1$，故 $\ell\ne p$，其重数必是 $q$ 的正倍数，矛盾。两段重叠，无遗漏。
* [Mihăilescu 2025，式 (2) 与定理 1](https://arxiv.org/pdf/2509.18275#page=1) 已提出含两个扭因子的更一般断言。其 v1 字面条件未明确剔除 $x=y=z=1,\epsilon=0$，这组数使左边等于 1。这里不靠该文本的无解表述，也不由此判断其非平凡情形的证明。Liu 的不等绝对值条件消除了歧义。
* 旧稿 [A075127.md](https://github.com/xiaopengu114-lang/math-research/blob/cab1dc7b28f1a2f7bb5f29ebe8f3d324c471dd61/proofs/a075127/A075127.md) 日期为 12 月 25 日，晚于 Liu。没有在所查公开材料中定位到更早以 A075127 为题且已站内验收的完整提交。检索不保证穷尽。两项丢番图排除均不主张首创。

## 3　从分支到全部安全完美幂

以下明确区分引用和推导。[第一层归约](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/reductions/oeis-a075127.R1.lean) 由 @tarnhold 给出，[第二层归约](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/reductions/oeis-a075127.R1.H2.R1.lean#L588-L710) 由 @lastguru-net 给出。用到的三个已证输入如下。

1. [第一层 H1](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/proofs/oeis-a075127.R1.H1.lean) 排除 $x^2=2u^q+1$，其中 $x\ge3,u\ge2$，$q$ 为奇素数。
2. [第二层 H1](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/proofs/oeis-a075127.R1.H2.R1.H1.lean) 断言奇数 $m\ge3$、奇素数 $p$ 且 $(m^p-1)/2$ 是平方时，$m^p=243$。
3. [第二层 H2](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/proofs/oeis-a075127.R1.H2.R1.H2.lean) 在 $m\ge3,y\ge2,2^{p-5}\le m$ 时排除 $m^p=2y^p+1$，$p$ 为奇素数。此处指数减法按自然数截断。

任取安全完美幂 $N$。$N=1$ 使半差为零，$N=3$ 不是完美幂，故半差大于 1。任一完美幂均可按指数的素因子重写成素数次幂。若 $N$ 是平方，输入 1 迫使半差为平方。

若 $N=m^p$ 为奇素数次幂，$m\ge3$ 必为奇数。半差若为平方，用输入 2。否则写成 $y^q$，$q$ 为奇素数。令 $U=(m-1)/2$，$V=N_p(m)$，则 $UV=y^q$ 且 $V\equiv p\bmod(m-1)$。当 $p\nmid U$ 时两因子互素，分别为 $a^q,b^q$。当 $p\mid U$ 时，展开 $(1+(m-1))^p$ 得 $V\equiv p\bmod p^2$，故 $v_p(V)=1$。于是 $U=p^{q-1}a^q$ 且 $V=pb^q$。若 $\ell\mid b$，则 $\ell\nmid m(m-1)$，$m$ 模 $\ell$ 的阶正是 $p$，所以 $\ell\equiv1\bmod p$。$V>p$ 保证 $b>1$。

$p\ge5$ 时第 2 节已排除两种形状，甚至适用于 $p=q$。若 $p=q=3$，输入 3 的下界只有 1。若 $p=3$ 且 $q\ne3$，则 $q\ge5$，使用第二层归约中已证明的 [Cubic.twist 与 Cubic.pure 两处调用](https://github.com/lefttosolve2/open-math-agents/blob/ab17029ef6ff216dedba15c409acf230c66f6506/reductions/oeis-a075127.R1.H2.R1.lean#L648-L689)，分别排除上述两种形状。形式上也可直接将输入 2、3 及 H3、H4 交给第二层 main，再将结果和输入 1 交给第一层 main。这里没有忽略底数下界。

因此只剩 $243=3^5=2\cdot11^2+1$ 及 $X^2-2Y^2=1$ 的正解给出的 $X^2$，反向包含由等式直接验证。

## 4　排序、递推和形式幂级数

令 $\alpha=3+2\sqrt2$。任一正解对应单位 $\beta=X+Y\sqrt2>1$，乘以合适的 $\alpha^{-j}$ 落入 $[1,\alpha)$，整系数及范数 1 不变。在该区间单位的共轭是其倒数，故 $\sqrt2$ 的系数非负。系数为 1 要求 $X^2=3$，系数至少 2 则单位至少为 $\alpha$。只剩单位 1，故 $\beta=\alpha^j$。于是

$$
b_j=X_j^2=\frac{\alpha^{2j}+\alpha^{-2j}+2}{4}
$$

严格递增，特征多项式为 $(T-1)(T^2-34T+1)$。因 $9<243<289$，有 $a(1)=9,a(2)=243$，$n\ge3$ 时 $a(n)=b_{n-1}$。因此 $n\ge6$ 时四个下标都落在同一段，

$$
a(n)=35a(n-1)-35a(n-2)+a(n-3).
$$

设 $F(t)=\sum_{n\ge1}a(n)t^n$。乘以 $D(t)=-1+35t-35t^2+t^3$ 后六次起系数为零。前五项 $9,243,289,9801,332929$ 给出

$$
F(t)=\frac{t(234t^4-8182t^3+7901t^2+72t-9)}{(t-1)(t^2-34t+1)}.
$$

常数项分母为 $-1$，故可在 $\mathbb Q[[t]]$ 内相除。取逐项半差也就得到 [A075114](https://oeis.org/A075114) 为 $Y_j^2$ 外加 121。

## 5　旧稿强命题的两次独立检查

旧稿使用下式 (S)

$$
m^p\ne 2y^q+1\qquad(m\ge3\text{ 奇},\ y\ge0,\ p\ge5,\ q\ge3)
$$

且允许任意整数指数。它比本题两项归约所需范围更广。主证明没有预设 (S)。

### 5.1　由已经证明的分类分支反推 (S)

假设相等，必有 $y\ge2$。若 $p$ 含奇素因子，按此因子改写后，第 3 节的奇素数次幂结论迫使 $m^p=243$，但 $y^q=121=11^2$ 与 $q\ge3$ 矛盾。否则 $m^p=x^2$。若 $q$ 含奇素因子，用第一层 H1 即得矛盾。只余 $4\mid q$，令 $z=y^{q/4}$，则 $x^2=2z^4+1$。

写 $x=2s+1$，得到 $2s(s+1)=z^4$。连续两数互素，奇的那个为 $u^4$，偶的那个为 $8v^4$，因为后者的 2 阶为 $3\bmod 4$。模 8 可知奇数比偶数大 1。故

$$
\frac{u^2-1}{4}\cdot\frac{u^2+1}{2}=v^4 .
$$

第二因子是第一因子的两倍加 1，故各为四次幂。第一因子又等于连续正整数 $(u-1)/2,(u+1)/2$ 之积，二者都得是四次幂，不可能。此处 $u>1$ 因 $s\ge1$ 且 $8v^4>0$。

### 5.2　不依赖 Liu 或站内归约的第二路线

本节从 OpenAI [Beal’s conjecture and primes of order three 原文](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex) 的二面体覆盖 $D$ 独立推出 (S)。这是以原文高度比较、局部测试和增量引理为输入的推导，没有重证整个谱高度理论。相对于 [旧稿第 2–5 节](https://github.com/xiaopengu114-lang/math-research/blob/cab1dc7b28f1a2f7bb5f29ebe8f3d324c471dd61/proofs/a075127/A075127.md)，改用 $D$ 上 $C$ 在 2 处阶为 1 的现成估计。五阶短旗权重 $1.05$ 已见于 [Gauss-K 的费马问题短评](https://www.alphaxiv.org/abs/2612.comment-beals-conjecture-primes-order-three)，此处重新计算并与三阶长旗配用。

设 $M=m^p$，$H=\log M$，$A=1,B=M,C=1-M=-2y^q$。三项非零两两互素、$A=B+C$ 且 $|A|$ 最小。若 $M<8192$，直接纳入后面的有限检查。下设 $M\ge8192$。记 $s=v_\ell(T)$ 为素数 $\ell$ 在唯一被其整除的项 $T$ 上的阶。对 $B$ 有 $s\ge5$，对 $C$ 的奇素因子有 $s\ge3$，在 2 处 $v_2(C)=1$ 或 $\ge4$。

[原文 L1270–1309](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L1270-L1309) 的高度比较在 $D$ 上取
$\gamma_v=0.13090\,v(B)+0.04202\,v(C)$。记 $\lambda_v=\gamma_v-\overline{g_v+\delta_v}$，横线是纤维平均，$v(\ell)=1$。有理整数输入在每个有理素数上的权重之和为 1。因而

$$
0.13090H+0.04202\log|C|
< H/6+R_D+\tfrac14\log3-0.256040+
\sum_\ell(\log\ell)\sum_{v\mid\ell}n_v\lambda_v .
$$

只用该原始比较，未把可能有一次因子 2 的输入当作三项皆 3-full。

**素数大于 3。** 在 $C$ 上由 [L2027–2045](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L2027-L2045) 得增益至少 $3(0.04202)+(s-3)0.107545/2\ge0.04202s$。三项均为单位时取零增益。

对 $B$，按 [L2047–2083](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L2047-L2083) 的短旗接触与驯分歧估计，允许 $c=s/2,d=s/2-1$。先取 $s=5$，即 $(c,d)=(5/2,3/2)$。在 [孤立频率公式 L1855–1871](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L1855-L1871) 取 $w=21/20\le c/2$，则 $z_1=10/7,z_2=50/21$，满足 $1\le z_1\le2\le z_2\le5$。用 $S_0=\frac14\log(4/3)<0.071921$，有

$$
\begin{aligned}
\tfrac{13}{10}g_v
&=\tfrac{21}{20}\bigl(\log(500/147)-\tfrac12\log10-S_0\bigr)+0.85\\
&>\tfrac{21}{20}(1.2241-1.15129256-0.071921)+0.85\\
&>\tfrac{13}{10}\cdot5\cdot0.13090 .
\end{aligned}
$$

往上每一阶用 [增量引理 L1934–1956](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L1934-L1956) 同时增加 $c,d$ 各 $1/2$、$w$ 增加 $1/4$，增益至少增加 $0.29349/2>0.13090$。因此 $\ell>3$ 无正损失。

**素数 3。** [L2555–2563](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L2555-L2563) 的基准损失不超过 $7/78$。若 $3\mid C$，目标速率 $0.04202$ 小于其允许的 $0.05112$。若 $3\mid B$，允许目标为 $4(0.12199)+(s-4)0.146745$，相对于所选目标的短缺在 $s=5$ 最大，为 $0.019795$。因而包括全为单位的情形，损失至多 $7/78+0.019795<0.11$。

**素数 2。** $B$ 为奇数。按 [L2188–2213](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L2188-L2213)，若 $s=v_2(C)=1$，损失不超过 $0.04202-1/26<0.004$。若 $s\ge4$，即使目标速率提高到 $0.05112$ 也有正节省。这里不需要另行估计野分歧导数。

**无穷处及合并。** 令 $a=1/M\le 2^{-13}$。和 [L3262–3268](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L3262-L3268) 一样，$a^{2/3}<0.0025$，$1.589^3>4+3(0.0025)1.589$，由正根表达式得 $R_D<\tfrac12\log1.589<0.232$。又 $H-\log|C|\le1/(M-1)<0.0002$。于是

$$
\begin{aligned}
(0.13090+0.04202-1/6)H
&<0.232-0.256040+0.36\log3+0.004\log2+0.04202(0.0002)\\
&<0.374745 < 60(0.13090+0.04202-1/6).
\end{aligned}
$$

最后用 $\log3<1.1$ 和 $0.69<\log2<0.694$，得 $H<60<87\log2$。小于 8192 的部分也满足 $M<2^{87}$。

**有限检查。** 脚本 [check.cjs](check.cjs) 对所有 $5\le p<87$ 及 $3\le m$ 为奇数、$m^p<2^{87}$ 的组合，精确检验 $(m^p-1)/2$。它小于 $2^{86}$，若为以 $y\ge2$ 为底的完美幂则 $q<87$。对 $q=3,4$ 用二分，初始上端为 $2^{\lceil86/q\rceil}$，对 $5\le q<87$ 预存所有界内幂。数值全用整数运算。102,820 组均未命中，故在上述公开高度输入下也得到 (S)。H3、H4 的两个反例分别给出 $m^p-1=2(ab)^q$ 和 $m^p-1=2(pab)^q$，从而均被排除。

脚本以有理数检查各项对数估计。对 $t>1$ 置 $u=(t-1)/(t+1)$，用 $\log t=2\sum_{j\ge0}u^{2j+1}/(2j+1)$，取前 $N$ 项，余项小于 $2u^{2N+1}/((2N+1)(1-u^2))$。脚本不验证高度比较本身。

## 6　旧稿、贡献和剩余验证义务

1. **对旧稿的检查。** 旧稿覆盖 $X$ 在 $v_2(A)=1$ 时，由 $v(1-t^4)=1$ 得 $v(1\pm t^2)=1/2,v(1\pm t)=1/4$。对 $t^4$ 为有理单位的情形，[一阶系数引理](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L1516-L1535) 支持 $v(\partial t)\ge-2$。把 $r=i(1+t)/(1-t)$ 写成整系数关系后，$v(r+i)=3/4$，再除以 $1-t$ 得 $v(\partial r)\ge-3/2$。由 $3U^2$ 为单位和 [整坐标传递](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L2360-L2368)，[零权重公式](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/build/main.tex#L1985-L2000) 给出损失至多 $0.10729+5/12<13/24$。未在这一步发现反例。两条新路线都绕开此步。本轮不裁定旧稿另题中的全部间距断言。
2. **外部依赖。** OpenAI [历史记录](https://github.com/openai/math/blob/main/history.md) 的 12 月 25 日新系列主要是 BSD 等结果，与此题直接有关的是 12 月 14 日的第 385 组。[Lean 范围说明](https://github.com/openai/math/blob/main/lean/docs/385.md) 区分了 Beal 的形式证明与论文证法。$2y^q$ 未必为三次以上的整数幂，不能只引 Beal。Liu 的 [来源记录](https://github.com/liuchangmath/perfect-powers/blob/lean-v1.0.0/CyclotomicFormsLean/OAI-SOURCE.md) 指向另一条具体依赖链，使用 OpenAI 形式化中的谱界、局部估计与循环覆盖桥接，并给出版本差异。这里没有把 OpenAI 论文的全部推论视为已形式化。
3. **本轮的工作。** 找到同范围先行定理，核对符号和量词，接回站内目标，给出强命题的初等补步及另一条 $D$ 上的显式估计和整数证书。这些是复核及专门化，不宣称首次证明两个分支或首次解决 OEIS 问题。
4. **尚待完成的工程核验。** 见 [复算范围](README.md#复算范围)。数学推导以具名的外部定理为依据，未留待猜测的 H3、H4 子情形。尚未从零重建 Liu 的整套依赖，也未完成与三项站内证明的同版本联编、独立内核重放或站内验收。若要求完全独立于上述所有谱高度成果的论证，本稿没有提供这种证明。

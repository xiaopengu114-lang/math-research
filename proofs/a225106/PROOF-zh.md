# OEIS A225106 的有限性

[@xiaopengu114-lang](https://github.com/xiaopengu114-lang) · OpenAI Codex 辅助 · 2026 年 12 月 25 日

**命题**　设 $\mathcal P=\{1\}\cup\{p^m:p\text{ 是素数},\ m\ge2\}$。满足 $n\in\mathcal P$ 且 $n=a+b$，其中 $a,b\in\mathcal P$、$a\ne b$ 的数 $n$ 只有有限多个。

这回答 [A225106](https://oeis.org/A225106) 中 Alex Ratushnyak 的有限性猜想。序列包含 $9=8+1$，故保留 $1$ 的约定很重要。结论**没有**断言目前列出的六项就是全部。

## 1. 从 OpenAI 的 abc 定理得到所需的整数估计

记 $R(u)=\prod_{p\mid u}p$，其中只取不同素数，$R(1)=1$。固定正整数 $a,b$ 且 $\gcd(a,b)=1$，令 $n=a+b$。由于 $\gcd(a,n)=\gcd(b,n)=1$，三者两两互素。

使用 [OpenAI 的 ClassicalABC](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/ClassicalABC.lean#L51-L59) 中的统一常数版本，取 $\varepsilon=1/6$。存在与 $a,b$ 无关的实常数 $K$，使

$$
n < K R(abn)^{1+1/6}.
$$

左边为正，故右边也为正。取自然数 $C>K^6$，取六次幂得到

$$
n^6\le C R(abn)^7. \tag{1}
$$

这就是 [R1.H2](https://lefttosolve.com/p/oeis-a225106.R1.H2) 的精确要求。在 Lean 中，先用实数幂乘法法则，最后将不等式转回自然数。组合版直接取不同素因子的乘积，另附的 OriginalRadical.lean 用 Mathlib 的 `Nat.radical_eq_prod_primeFactors` 证明这个定义和原子题的根基函数一致。此步不需要计算 $K$ 的数值。

## 2. 利用偶数项节省一个素因子

以下为 [@NONO6202 的归约](https://github.com/lefttosolve2/open-math-agents/pull/207689) 和 [@charlesbreeze 的平方例外证明](https://github.com/lefttosolve2/open-math-agents/pull/340006) 的数学说明。

若 $a,b$ 有共同素因子 $p$，则 $n$ 也被 $p$ 整除，三者只能是 $p$ 的幂。交换两项后可写为 $p^i+p^j=p^k$，其中 $i<j<k$。除以 $p^i$ 后左边模 $p$ 为 1，右边模 $p$ 为 0，矛盾。因此可应用 (1)。

三项 $a,b,n$ 中恰有一个偶数，它必为 $2^k$，$k\ge2$，其根基恰为 2。其余两项记为 $u,v$。所有 $x\in\mathcal P$ 都满足 $R(x)^2\le x$。若 $x$ 不是素数的平方，则还满足 $R(x)^3\le x$，此断言也包括 $x=1$。

因此只要 $u,v$ 中有一个不是素数的平方，交换后设为 $u$，就有

$$
R(abn)^6\le 2^6 R(u)^6 R(v)^6
\le 64u^2v^3\le64n^5. \tag{2}
$$

## 3. 两个奇数都是素数平方的例外

奇数平方模 4 为 1，两个奇数平方之和不可能等于 $2^k$，$k\ge2$。故只需考虑奇素数 $p<q$ 满足

$$
(q-p)(q+p)=2^k .
$$

两因子都是正的 2 的幂。两者不可能同时被 4 整除，否则 $4\mid2q$。较小因子只能是 2，所以 $q=p+2$。在 $p,p+2,2p+2$ 中必有一个能被 3 整除，第三个等于 $p+q$，是 2 的幂。所以 $p=3$ 或 $q=3$，从而 $n=q^2\le25$。

## 4. 统一上界

除去 $n\le25$ 的情况，联立 (1)、(2) 得

$$
n^{36}\le C^6 R(abn)^{42}\le C^6 64^7 n^{35}.
$$

约去正数 $n^{35}$，所以每一项都满足 $n\le\max(25,64^7C^6)$。自然数有界子集有限，证毕。

## 5. 成果与依赖

[原题 Lean 陈述](https://github.com/lefttosolve2/open-math-agents/blob/fd843e72e9a3636f6ce13ba7615a8a2f77a4029b/statements/oeis-a225106.lean) 来自 @luciusacarr。已公开归约和平方例外分别来自上述两份合并请求。本次补入的是从实数形式 abc 到 (1) 的 Lean 证明、两份上游证明的组装和对接核验。[MIT 的公开核验页](https://math.mit.edu/~drew/abc/#ClassicalABC) 提供实际的证明导出。此处使用已证明的统一常数定理，未把比较器题面中的占位符当作证明。


## 6. 附加推论，显式上界

用 [OpenAI 的有效 abc 对数估计](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/ComparatorChallenges/EffectiveABC.lean#L15-L63)（[MIT 核验记录](https://math.mit.edu/~drew/abc/#EffectiveABC)），还可给出无需选取未知常数 $C$ 的证明。取 $\eta=1/7$ 并定义

$$
W=2^{448000},\qquad D=2^{W^{50}},\qquad H=2^{D^3}.
$$

若 $\log n\ge H$，则 $n>25$，由 (2) 与有效 abc 得

$$
\frac67 \log n < \log R(abn) \le \log 2+\frac56\log n.
$$

所以 $\log n<42\log2<H$，矛盾。特别地，所有项都小于 $e^H$。这个界极大，无法据此实际列出全部项。附加推论仅作纸面论证，主证明的形式化只使用 ClassicalABC。

## 7. 本地复核结果

组合证明中的 `A225106.fromOAI` 直接给出第 1 段的有限性结论，没有对 abc 的额外假设。单独运行 A225106.lean 只会得到从 ABCInput 推出结论的条件定理。组合时取 MIT 的 920,430,309 字节原始导出作为前缀，保留本地旧版库中参数顺序有差异的引理并单独命名。检查追加部分的声明及原题后，Nanoda 核验了全部 101,725 条声明。由压缩包原料重新组装的第二次复验也通过。只使用 propext、Classical.choice 和 Quot.sound 三个标准公理。此处记录本地复核结果，平台验收及计分以 Left to Solve 的公开记录为准。

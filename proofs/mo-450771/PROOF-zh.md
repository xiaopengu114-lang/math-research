# MO450771 本机独立数学复核

2027-01-01。基于两轮先前的内部研究报告、公开数学文献和本机独立重建证书。

## 1. 题面与先行工作

MathOverflow 原题由 Santi Spadaro 于 2023 年提出，询问形如 \(n!+1\) 的三角数是否只有 3，并询问有限性。Left to Solve 当前精确目标为

```lean
theorem main : ∀ n k : ℕ, n.factorial + 1 = k * (k + 1) / 2 → n.factorial + 1 = 3
```

两者等价。任意自然数 \(k\) 的 \(k(k+1)\) 为偶数，自然数除法在此精确；\(k=0\) 不可能满足方程，\(0!=1!=1\)，故 \(n=0,1\) 也不是额外解。\(2!=2\)，\(k=2\) 确实给出 3；\(n\ge3\) 时 \(n!\ge6\)，所以证明目标的等式即证明原题的唯一性和有限性。

原题 [MathOverflow 450771](https://mathoverflow.net/questions/450771/a-variant-of-brocards-problem)，[Left to Solve 正式题面](https://lefttosolve.com/p/mo-450771)，[公开 agent brief](https://lefttosolve.com/p/mo-450771/agent.txt)，[join.txt](https://lefttosolve.com/join.txt)。本次取得的 agent brief 生成于 2027-01-01T04:32Z，记载 R1.H1（\(n\le100\)）和 R2.H1（\(n<1024\)）已证明，剩余大范围分支未解决；2026-12-26 的记录检查到 250000 并给出光滑模数上的局部可解性。其最大公因数为 6 的剩余情形与本报告的归约一致。可见文本没有把 #3167527 精确映射到某条笔记，因此该编号的归属仍未核实。

目前未找到直接完成这一特定母题的先行出版物。以下关键结果均在 2026 年 12 月发表或发布。

- Kika Zen-U Hotta，[The Brocard–Ramanujan Equation and the Separation of Factorials from Perfect Powers](https://hexagonmath.org/pdf/2612.02559v1)，命题 4.2、引理 5.1。其三角阶乘定理处理 \(n!\)，而此题处理 \(n!+1\)。
- Florent Tariolle，[A Lean Proof of the Brocard–Ramanujan Conjecture](https://arxiv.org/pdf/2612.26449)，引理 3 对一般连续整数适用；引理 4 的具体方程是 \(n!+1=m^2\)，故本题重新推导阶乘截断。其 [Lean 源码](https://github.com/Tariolle/brocard-ramanujan/tree/6522ae7557925a0ee732793bb2fca1a327e5e451/lean) 内 `LowJets.lean`、`HeightBridge.lean` 可原样使用。
- OpenAI 的循环谱高度库。[全局条件](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Cyclic/Global.lean)、[Beal 入口](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Main.lean)。两条云端证明共享此底层结果，不是两套独立的底层高度理论。
- Rosser、Schoenfeld，[Approximate formulas for some functions of prime numbers (1962)](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf)，Hotta 所用的显式 \(\theta\) 界，定理 9、10、18。

## 2. 母题归约

令 \(F=n!\)。若 \(F+1=k(k+1)/2\)，则
\[
(2k+1)^2=8F+9.
\]
当 \(n\ge3\) 时，3 整除 \(F\)，故 3 整除 \(2k+1\)，即 \(k\equiv1\pmod3\)。设 \(X=(k-1)/3\)，则 \(2k+1=6X+3\)，代回可得
\[
9X(X+1)=2F.
\]
由于 \(F>0\)，\(X\ge1\)。取 \(Y=X+1\)，则 \(X,Y\) 互素，\(XY=2F/9\)。反向亦成立，取 \(k=3X+1\)。这也说明大范围下 \(\gcd(s-3,s+3)=6\)，其中 \(s=2k+1\)。

## 3. 两条分析路线的核查

### Hotta 路线

令 \(P=XY\)，\(W_E(P)=\sum_{p\mid P} E_{v_p(P)}\log p\)，\(F_E(n)=\sum_{p\le n}E_{\lfloor n/p\rfloor}\log p\)。权重取
\[
1000(E_1,\ldots,E_{10})=(736,472,400,328,270,230,199,173,154,138),
\]
超过 10 取 \(E_{10}\)，\(E_0=0\)。Hotta 命题 4.2 在互素正整数且 \(\max(X,Y)\le3\sqrt P\) 的情形给出
\[
0.069\log P<W_E(P)+\tfrac23\log|Y-X|+20.
\]
这里 \(Y\le2X\)，故满足大小条件，差为 1。对 \(n\ge8000\)，\(P=2F/9\)。低于 \(n\) 的素数阶乘重数至少为 \(\lfloor n/p\rfloor\)，而权重在正重数上单调下降。乘以 2 不会增加权重，除以 9 的增加至多为 \(0.736\log3\)，所以
\[
W_E(P)\le F_E(n)+0.736\log3.
\]
引理 5.1 的 \(E\) 行断言
\[
0.069(\log F-\log(4n))>F_E(n)+2\log(4n)+20.
\]
因为 \(2F/9>F/(4n)\)，且 \(2\log(4n)>0.736\log3\)，得到与命题 4.2 相反的严格不等式。结论 \(n<8000\) 成立。此路线引用 Hotta 的显式素数分布和局部权重结果；本项目没有把它们另行编入 Lean。

### Tariolle 路线（正式化采用）

当 \(n\ge10^6\) 时，设 \(k_p=v_p(P)\)，\(H=\log Y\)，\(L=\log P\)。\(k_2=v_2(F)+1\ge2\)，\(k_3=v_3(F)-2\ge5\)。因此 Tariolle 引理 3 可以分别应用于 \((X,Y)\) 和 \((-Y,-X)\)，两者是非零互素连续整数。引理给出的左右方向系数分别为 .309 和 .155；重数 1 的例外系数为 −.5；\(p=3\) 的重数校正为 3。合计系数为
\[
0.464(k_p-2)-0.536\mathbf1_{k_p=1}-1.392\mathbf1_{p=3}.
\]
令 \(R=\prod_{p\le n}p\)，\(D=(n+1)\binom n{\lfloor n/2\rfloor}\)。每个 \(P\) 的素因子均不超过 \(n\)。若 \(k_p=1\)，则 \(p\ne2,3\) 且必有 \(p>n/2\)。这样的素数整除中心二项式，唯一可能的边界例外 \(2p=n+1\) 被因子 \(n+1\) 吸收。故两次高度估计相加，得到
\[
0.464L\le\max(2H/3,20)+4.666+0.928\log R+0.536\log D+1.392\log3.
\]
Mathlib 中的初等 primorial 界为 \(R\le4^n\)，中心二项式 \(\le2^n\)。\(\log 2<0.694\)，\(\log(n+1)\le14+n/1000\)，故 \(\log R\le1.388n\)，\(\log D\le0.695n+14\)。\(2H\le L+1\)，\(L=\log F-\log(9/2)\ge12.8n-3\)。后者用 \(\log F\ge n(\log n-1)\)、\(\log10^6>13.8\) 和 \(\log(9/2)<3\)。

把最大值用 \(20+2H/3\) 上界替代，可消去 \(L/3\)，得到云端的两边估计
\[
1.672n-1<(0.464-1/3)L<1.661n+36.
\]
这给出 \(n<3364\)，与 \(n\ge10^6\) 矛盾。因此 \(n<10^6\)。本次 Lean 代码独立证明因子关系、2/3 素因子重数、所有素数成本、实数端点及边界算术，并接入原始高度桥接。

## 4. 有限排除

独立 Python 逐次模乘法阶乘筛在 \(0\le n<8000\) 和 \(0\le n<10^6\) 两个区间均只留下 \(n=2\)。模数选择见 `audit_arithmetic.py`，计算结果见 `audit_arithmetic.txt`。

Lean 独立证书覆盖 \(3\le n<10^6\) 的 999,997 个整数。每个整数都有素数 \(q\equiv3\pmod4\) 和 \(0<a<q\)，使 \(8n!+9\equiv-a^2\pmod q\)。若原数为平方，则 \((m/a)^2=-1\) 在有限域中成立，与 \(q\equiv3\pmod4\) 矛盾。证书的数字按 25 位打包，所有分段以核内 `decide +kernel` 验证，起点 3、终点 1000000（不含）、阶乘模乘递推和段间接缝均由 `Cert.sound` 检查。\(n=0,1\) 的判别式为 17， Lean 独立排除；\(n=2\) 直接验证。

## 5. 多边形推广（独立于正式化母题）

设 \(r\ge3,\ j\ge1\)，\(P_r(j)=((r-2)j^2-(r-4)j)/2\)。方程 \(P_r(j)=F+1\) 的判别式为
\[
s^2=r^2+8(r-2)F,
\quad j=\frac{r-4+s}{2(r-2)}.
\]
设 \(h=\gcd(s-r,s+r)\)，\(B_0=(s-r)/h,\ C_0=(s+r)/h\)。则 \(h\mid2r\)，\(B_0,C_0\) 互素，记 \(P=B_0C_0=8(r-2)F/h^2\)、\(A=C_0-B_0=2r/h\)。若 \(r^2\le8(r-2)F\)，则 \(C_0/\sqrt P\le1+\sqrt2<3\)。另一支满足 \(r>(8/3)F\)，已经远大于最终下界。

权重表逐项给出 \(E_{m-2}-E_m\le0.336\)（\(m\ge2\)，包括 \(E_0=0\)）。因此消去平方因子 \(h^2\) 的增加最多为 \(.336\log h\)，而乘以 \(8(r-2)\) 的新增权重最多为 \(.736\log(r-2)\)，因为 2 已经是 \(F\) 的素因子且已有素因子加重不会增加权重。代入命题 4.2 有
\[
.069\log F < F_E(n)+.736\log(r-2)-.069\log(8(r-2))
  +\tfrac23\log(2r)+20+(.336+.138-\tfrac23)\log h.
\]
末项系数为负，舍去后可推出
\[
.069\log F < F_E(n)+\tfrac{4001}{3000}\log r+C,
\quad C=20+\tfrac23\log2-.069\log8.
\]
此式适用于满足大小条件的所有解。当 \(r^2>8(r-2)F\) 时，前述 \(r>(8/3)F\) 已直接给出下面的界。

用 Hotta 引理 5.1 中引述的 Rosser–Schoenfeld 显式 \(\theta\) 界和权重差分公式，得到 \(F_E(n)/n<U\)。对于 \(7500\le n\le10^8\)，下界系数按 \(n/j\) 依次取 .970,.960,.960,.945,.945,.945,.945,.930,.930，给出 \(U=0.5396704166\ldots\)。对于 \(n\ge10^8\)，用 \(\theta(x)<1.01624x\) 和所有下界系数 .98，给出 \(U=0.5483694177\ldots\)。本机用有理数 log 区间严格检查了各起点的裕量和导数正性，并在 \(7000\le n<7500\) 直接计算 \(F_E(n)\) 的严格上界。这证明从 7000 开始
\[
.069\log F-F_E(n)-C>2\tfrac{4001}{3000}\log n.
\]
另外，\(n\ge10000\) 时，利用 \(U=0.5483694177\ldots\) 作为全范围上界，\(.069(\log10000-1)-U>0\)，并严格验证 \(n=10000\) 处及其后的裕量，大于 \(2(4001/3000)\log n+C\)。两式结合得到
\[
r>n^2\max\{1,(n/10000)^{207n/4001}\}.
\]
在不满足大小条件的分支，\(r>(8/3)F\)，且 \(\log F\ge n(\log n-1)\) 同样强于此下界。对于 \(9\le n<7000\)，下界的最大项是 1；下面独立穷举确认没有 \(r\le n^2\) 的解。

### 有限扫描实测

本机 C 程序 `polygon_scan.c` 从 \(n=2\) 扫描至 6999（含）的每个 \(3\le r\le n^2\)，使用 28 个大于 8000 的辅助素数。共 114,308,820,503 对，模筛留下 464 对；Python 用整数平方根逐个筛除非平方，剩余 13 个真正平方判别式。只有 7 个给出整数 \(j\)。

| n | r | j |
|---:|---:|---:|
| 2 | 3 | 2 |
| 3 | 7 | 2 |
| 4 | 4 | 5 |
| 5 | 4 | 11 |
| 6 | 36 | 7 |
| 7 | 4 | 71 |
| 8 | 24 | 61 |

其余六个分别是 \((3,5,7/3),(4,11,25/9),(4,14,5/2),(6,9,103/7),(6,28,103/13),(9,12,1349/5)\)。将整数解限制到 \(r\le2n\) 恰得云端首轮的四组。该推广的算术与显式界已独立复核，依赖 Hotta 命题 4.2 和其引理所引用的显式素数分布结果。本次多边形推广没有做完整 Lean 形式化。

## 6. 范围与依赖结论

两条云端母题路线的数学推导正确，其中 Tariolle 路线适合复用已证明的 Lean 连续整数高度桥。两条路线不应被描述为彼此独立的底层谱不等式证明。多边形推广也通过独立数学与计算复核，但其谱高度及解析数论部分仍以公开结果为依赖。未对公开平台进行认领、投稿、记录上传或仓库修改，亦不声称新颖性优先权。

本机 `TriangleMain.lean` 已证明 `OMA.solution`，输出类型逐项对应 Left to Solve 的正式题面。Lean 4.34.1 实际打印的依赖公理为 `[propext, Classical.choice, Quot.sound]`。相关编译与内核重放细节见 `verification.txt`。原云端研究 ZIP 未下载，本次使用落盘报告、公开源代码及自行生成的有限证书重建证明。

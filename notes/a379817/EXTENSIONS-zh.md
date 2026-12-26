# 任意二进制字的分解与校准系数的分母

**A379817 附篇 · 2026-12-26**

本文给出一个共同推广。取参数 $\lambda=0$ 恢复 A379817，取 $\lambda=1$ 恢复 [A379819](https://oeis.org/A379819)。后者的三式和校准解唯一性已有 [PR 132179](https://github.com/lefttosolve2/open-math-agents/pull/132179) 证明，这里利用了该证明的升降算子思路。附篇的重点是任意参数下的显式逆、精确分母和全体前后缀组合的整数矩阵分解。下文的优先权尚待外部复核。

## 1　参数与标量序列

定义 $g_h=h(h+1)+\lambda$（$h\ge1$），$P_j=\prod_{h=1}^j g_h$，$P_0=1$。除特别说明外，参数可为任意有理数，所有无除法的多项式恒等式也可在 $\mathbb Z[\lambda]$ 中理解。

由 $e_0=(1,0,\ldots)^{\mathsf T}$ 开始，从左向右读二进制字。读 1 施加 $U$，读 0 施加 $D$，其中
$$
(Ux)_j=(j+1)x_j+x_{j-1},\qquad
(Dx)_j=(j+1)x_j+g_{j+1}x_{j+1},
\qquad x_{-1}=0 .
$$
所有向量均有有限支撑。读完字 $u$ 的向量记作 $X_u$，$b_\lambda(u)=(X_u)_0$。因 $De_0=e_0$，可直接用非负整数代替字。$X_u(j)=0$ 对 $j>w(u)$ 成立，且 $X_{1^a}(j)=S(a+1,j+1)$，与参数无关。

**标量刻画。** $b_\lambda(0)=1$，$b_\lambda(2n+1)=b_\lambda(n)$。对 $n=2^v(2r+1)>0$，
$$
 b_\lambda(2n)=b_\lambda(n)+b_\lambda(n-2^v)
 +b_\lambda(2n-2^v)+\lambda b_\lambda(r).\tag{A}
$$
事实上坐标相减给出
$$DU-UD=U+D+\lambda e_0e_0^{\mathsf T}.$$
对 $j\ge1$，对角差为 $g_{j+1}-g_j=2(j+1)$，在 $j=0$ 为 $g_1=2+\lambda$，两条副对角与 $U+D$ 相同。右乘 $X_r$、左乘 $e_0^{\mathsf T}D^v$ 即得 (A)，其中 $UD$ 项对应 $2^v(4r+1)=2n-2^v$。右端只含更小下标，所以标量递推也唯一决定序列。特别地 $r=$ [A025480](https://oeis.org/A025480)$(n-1)$，这验证了 $\lambda=1$ 时为 [A379818](https://oeis.org/A379818)。

## 2　无需求逆的校准公式

令 $B_m(n)=b_\lambda(2^m(2n+1))$。如主文式 (4) 的归纳，
$(D^m)_{0,j}=P_j S(m+1,j+1)$。读完 1 再读 $m$ 个 0 得
$$
 B_m(n)=\sum_{j=0}^m P_j\big[(j+1)S(m+1,j+1)
                   +g_{j+1}S(m+1,j+2)\big]X_n(j).\tag{B}
$$

令 $H_i=\sum_{m=0}^i s(i+1,m+1)B_m(n)$。一次斯特林反演将式 (B) 化为双对角关系
$$
H_i=P_i\big((i+1)X_n(i)+X_n(i-1)\big),\qquad X_n(-1)=0 .
$$

写 $G(i,k)=\prod_{h=i+1}^k g_h$，定义
$$
a_{k,m}=\sum_{i=m}^k(-1)^{k-i}\frac{i!}{k!}\,G(i,k)\,s(i+1,m+1).\tag{C}
$$
则 $a_{k,k}=1$，且
$$
\boxed{\sum_{m=0}^k a_{k,m}B_m(n)=(k+1)P_k X_n(k).}\tag{D}
$$
证明只需把 $H_i$ 乘以 $(-1)^{k-i} i!G(i,k)/k!$ 后求和。因 $P_iG(i,k)=P_k$，所有低于 $k$ 的坐标两两抵消。证明未除以 $P_i$，包括它为零的情形。

取 $N_a=2^a-1$。与主文相同，$M_{a,m}=B_m(N_a)$（$0\le a,m<k$）满足
$$
\det M=\prod_{j=0}^{k-1}(j+1)P_j.
$$
理由是 (B) 的系数矩阵为下三角，对角为 $(j+1)P_j$，全 1 字的行矩阵为单位下三角。当 $P_k\ne0$ 时，唯一校准解、分母及归一化行分别为
$$
 R_\lambda(k,j)=-a_{k,j-1},\qquad f_\lambda(N_k,k)=(k+1)P_k,\qquad
 T_\lambda(n,k)=X_n(k).
$$
$\lambda=0$ 时由主文得 $a_{k,m}=s(k+2,m+2)$。$\lambda=1$ 时反向编号 $C(n,i)=X_n(w(n)-i)$ 的偶数式在主文基础上多一项 $C(n,i-1)$（$1\le i\le w(n)$），正是 A379819 的变化。该题本身没有要求给出 $R_1$ 的显式值。

**奇异参数。** 若 $\lambda=-h(h+1)$，$h\ge1$，则 (B) 中 $j\ge h$ 的贡献全部消失，矩阵秩恰为 $\min(k,h)$，因为左上 $\min(k,h)$ 阶子式可逆。式 (D) 仍给一组校准解。$k=h$ 时解唯一但归一化分母为零，$k>h$ 时解空间仿射维数为 $k-h$。此时所有解在任意前缀上的残差都为零，因为前 $h$ 个全 1 校准行已能检出前 $h$ 个坐标的任意线性组合。

## 3　分母定理

取非负整数 $\lambda$，$k\ge1$。由式 (C)，
$$R_\lambda(k,k)=\binom{k+2}{2}+\frac{\lambda}{k}.$$
所以第 1 至 $K$ 行全部为整数的充要条件为 $\operatorname{lcm}(1,\ldots,K)\mid\lambda$。必要性看每行最后一项。充分性来自
$i!G(i,k)/k!=\prod_{h=i+1}^k(h+1+\lambda/h)$。在此参数族中，只有 $\lambda=0$ 使所有行均为整数。

更精确地，令 $d_k$ 为第 $k$ 行各 $R_\lambda(k,j)$ 的最小公分母，则
$$
\boxed{d_k=\operatorname{lcm}_{0\le i\le k}
 \frac{k!}{\gcd(k!,i!G(i,k))}.}\tag{E}
$$
因为从权向量 $((-1)^{k-i}i!G(i,k)/k!)_i$ 到 $(a_{k,m})_m$ 只是右乘整数单位三角阵 $(s(i+1,m+1))_{i,m}$，逆矩阵也整。两向量最小公分母相同，去掉末项 1 和改号都无影响。

**邻题的推论。** 对 $\lambda=1$，若素数 $p\equiv2\pmod3$，则
$v_p(d_k)=v_p(k!)$。事实上 $h^2+h+1$ 模 $p$ 无根，否则有非平凡三次单位根（$h=1$ 只可能在 $p=3$），与 $3\nmid p-1$ 矛盾。故式 (E) 的 $i=0$ 项已给出全部 $p$ 次幂。这解释了即使 A379819 的三角形为整数，校准系数仍会出现很大的分母。例如 $R_1(2,1)=-16,\ R_1(2,2)=13/2$。

## 4　所有前后缀的整数矩阵

令 $v^*$ 表示把字 $v$ 倒序并逐位互补。对任意字 $u,v$ 有
$$
 b_\lambda(uv)=\sum_{j\ge0}P_j X_u(j)X_{v^*}(j).\tag{F}
$$
取双线性型 $\langle x,y\rangle=\sum_j P_jx_j y_j$。由 $P_{j+1}=g_{j+1}P_j$ 直接得 $\langle Ux,y\rangle=\langle x,Dy\rangle$，交换 $U,D$ 也成立。把后缀 $v$ 在 $\langle X_{uv},e_0\rangle$ 中逐位移到右侧就得到 (F)，即使双线性型退化也成立。

固定前后缀长度 $p,q$，取所有字构成 $2^p\times2^q$ 矩阵 $K_{u,v}=b_\lambda(uv)$，令 $r=\min(p,q)$。**在 $\mathbb Z[\lambda]$ 上可用可逆整多项式行列变换把 $K$ 化为矩形对角阵，主对角前 $r+1$ 项为 $P_0,\ldots,P_r$，其余全零。** 这不依赖多项式环为主理想环的假设。

由 (F)，$K=A\operatorname{diag}(P_0,\ldots,P_r)B^{\mathsf T}$，其中 $A_{u,j}=X_u(j)$，$B_{v,j}=X_{v^*}(j)$。分别选 $u=0^{p-i}1^i$、$v^*=0^{q-i}1^i$，$0\le i\le r$，两块子阵都是 $(S(i+1,j+1))_{i,j=0}^r$。把选中行移到顶部、左乘该子阵的整逆、用顶部单位阵消去余行，即可将两个因子各自化成上为单位阵、下为零的矩阵。结论成立。

特别地，对非负整数参数，这是整数 Smith 标准形，因为 $P_j\mid P_{j+1}$。对 A379817 所用的 $b$，非零不变因子正为 $j!(j+1)!$（$0\le j\le r$）。故模素数 $\ell$ 的秩精确为 $\min(r+1,\ell-1)$。这里 $K$ 是所有切分的矩阵，与第 2 节中间固定插入一个 1 的校准矩阵 $M$ 不同。


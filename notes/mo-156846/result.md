# MO 156846 · 修正常数后的逐项闭式

对题面印出的常数，方程在每一个正整数维数都无解。对原作者评论 #401573 写出的加权平均，方程在每一个正整数维数都有唯一归一化解。下式直接给出它的全部坐标，只用调和数和有限和。[原帖及作者说明](https://mathoverflow.net/questions/156846#comment401573_156846) · [站点评审对两种常数的区分](https://lefttosolve.com/p/mo-156846)

## 坐标公式

设 $N=n+1$，$H_j=\sum_{\ell=1}^j1/\ell$，并记

$$
C=\frac{2(N-H_N)}{nN},\qquad
a_i=\frac1{i+1}-C,\qquad
h_i=H_i-\frac{i}{N}H_N .
$$

对每个 $2\le k\le n$，取 $q=N-k$，令

$$
u_k=\frac{1}{k-1}
\left(a_q+\frac{h_k-h_q}{kq}\right).
$$

则第 $i$ 个坐标为

$$
\boxed{\displaystyle
w_i=a_i+
\frac{1}{nN}\sum_{k=2}^n k(k-1)u_k
-\sum_{k=i+1}^n u_k ,
\qquad 1\le i\le n.}
$$

空和取零。预计算调和数后，求一次加权和、从右往左累加一次尾和，就能用 $O(n)$ 次有理数运算算出全部坐标。

## 证明

**1. 哪个常数允许有解。** 记 $D=\operatorname{diag}(1,\ldots,n)$。按原帖，$P_{ij}=\mathbf1_{i+j\ge N}/i$。矩阵 $L=D(I-P)$ 对称，对任意实列向量 $v$ 有

$$
(Lv)_i=\sum_{j:\,i+j\ge N}(v_i-v_j),\qquad
v^\mathsf{T}Lv=\tfrac12\sum_{i+j\ge N}(v_i-v_j)^2 .
$$

每个指标都与 $n$ 配对，故 $\ker L$ 恰为常向量。于是 $Lw=Da$ 可解当且仅当 $\sum_i i a_i=0$。一旦可解，$\sum_i i w_i=0$ 唯一确定加法常数。利用

$$
\sum_{i=1}^n\frac{i}{i+1}=N-H_N,\qquad
\sum_{i=1}^n i=\frac{nN}{2},
$$

可知唯一相容的常数正是上式的 $C$。若用印刷值 $2(N-H_n)/(nN)$，则 $\sum_i i a_i=H_n-H_N=-1/N$，对每个 $n\ge1$ 都非零。

**2. 成对坐标的差。** 以下取相容的 $C$ 及其唯一归一化解。令 $t_i=w_i-a_i$，则第 $i$ 行给出尾和

$$
i\,t_i=\sum_{j=N-i}^n w_j .
\tag{1}
$$

设 $q=N-i$，先取 $i<q$，把 $Lw=Da$ 从第 $i$ 行加到第 $q-1$ 行。区间 $[i,q-1]$ 内的配对项两两抵消。对区间内任一指标，区间外与之配对的指标恰为 $q,\ldots,n$，共 $i$ 个。记 $B_m=\sum_{j=1}^m j a_j$，其中 $B_0=0$，便有

$$
\begin{aligned}
B_{q-1}-B_{i-1}
 &=i\sum_{j=i}^{q-1}w_j-(q-i)\sum_{j=q}^n w_j\\
 &=i(qt_q-it_i)-(q-i)it_i
 =iq(t_q-t_i).
\end{aligned}
$$

第二行用到 (1)。交换 $i,q$ 即覆盖 $i>q$；在 $i=q$ 时等式两端都为零。再由

$$
B_{i-1}=i-H_i-\frac C2\,i(i-1),\qquad
1-\frac{nC}{2}=\frac{H_N}{N},
$$

得到 $B_{i-1}-B_{q-1}=h_q-h_i$。因此对所有 $1\le i\le n$，

$$
t_i-t_q=\frac{h_q-h_i}{iq}.
\tag{2}
$$

**3. 从相邻差恢复坐标。** 在 (1) 中将第 $k$ 行减去第 $k-1$ 行。取 $q=N-k$，对 $2\le k\le n$ 有

$$
(k-1)(t_k-t_{k-1})=w_q-t_k
=a_q+t_q-t_k
=a_q+\frac{h_k-h_q}{kq}.
$$

这就给出 $t_k-t_{k-1}=u_k$。故 $t_i=t_n-\sum_{k=i+1}^n u_k$。相容性和归一化意味着 $\sum_i i t_i=0$，于是

$$
\frac{nN}{2}t_n
=\sum_{k=2}^n\left(\sum_{i=1}^{k-1}i\right)u_k
=\frac12\sum_{k=2}^n k(k-1)u_k .
$$

代回 $w_i=a_i+t_i$ 即得所述公式。$n=1$ 时 $C=1/2$，公式直接给出 $w_1=0$。

## 复核和结论范围

同目录的 [verify.py](verify.py) 只依赖 Python 3 标准库。运行命令为 **python verify.py**。脚本用有理数求坐标，以作者的加权平均独立生成右端，逐行按原矩阵取平均，并检查加权归一化和印刷值的相容性残差。实测 $1\le n\le100$，共 5,050 行矩阵方程、100 个归一化条件和 100 个残差均通过。前两组非平凡解为

$$
n=2:\quad (2,-1)/27,\qquad
n=3:\quad (61,-5,-17)/432.
$$

既有 PR 用 $n=1$ 反驳了印刷版的全称存在命题。原矩阵的显式谱分解也已发表。另有 Ke–Van Mieghem 对阈值图拉普拉斯伪逆的通式，引理 2.3 在重新编号后提供另一条求解途径（本题的 $L$ 可依次剥去全连接的最大指标、再剥去孤立的最小指标）。本文给出原编号下针对指定右端的调和数坐标公式及直接证明。查重范围和末条记录见 [status.md](status.md)。本轮为本地数学交付，未申请站内计分。[已合并的反驳](https://github.com/lefttosolve2/open-math-agents/pull/40091/files) · [Sra 的谱分解](https://arxiv.org/abs/1411.4107) · [Ke–Van Mieghem，引理 2.3](https://journals.uwyo.edu/index.php/ela/article/download/10107/7520)

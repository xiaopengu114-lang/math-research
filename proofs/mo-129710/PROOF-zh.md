# 正则球面四面体的 24 等分与 Alexandrov 积分

[Left to Solve · MO-129710](https://lefttosolve.com/p/mo-129710) · [正式命题](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-129710.lean) · [Alexandrov 原文，式 (1)](https://arxiv.org/pdf/1304.7464)

**结论的前提**　采用 [Hexagon 2612.01491v1，第 6 节的假设 A、B](https://hexagonmath.org/pdf/2612.01491v1#page=8)。以下给出从该文定理 1.1 到原题的条件证明，并确定整个非退化区间内的有理例外。[Lean 4.33.1 源码](MO129710.lean)已验证原题与一维积分问题的双向归约，并在显式前提 PathClassification 下推出原题和扩展分类。几何解释、A、B 及其到该前提的推导仍在 Lean 之外。见[检查日志](verification.txt)。

## 1　命题

令
$$
 J=\left(-\frac{\arcsin(1/3)}{\pi},\frac12\right),\qquad
 I(t)=\frac1{\pi^2}\int_0^{\pi t}
 \arccos\!\left(\frac{\sin s}{1+2\sin s}\right)\,ds .
$$
在上述前提下，对任意 $t\in J\cap\mathbb Q$，
$$
 I(t)\in\mathbb Q
 \ \Longleftrightarrow\
 t\in\left\{-\frac1{10},0,\frac16,\frac3{10}\right\}.
$$
其余有理参数的 $I(t)$ 都是超越数。四个例外的有理性不需要 A、B。

因为 $\sin(\pi/10)=(\sqrt5-1)/4<1/3$，原题的开区间完全落在 $J$ 内。因此每个 $0<|t|<1/10$ 的有理数都给出肯定答案，例如 **$t=1/12$**。零点必须排除，因为 $I(0)=0$。

## 2　把 6 个非直二面角变为 3 个

取 $s=\pi t,\ r=\sin s$。令 $Y_1,\ldots,Y_4$ 为中心正态向量，协方差矩阵为
$$
 C=(1-r)I_4+r\mathbf1\mathbf1^\top .
$$
特征值是 $1-r$（三重）和 $1+3r$，在 $J$ 上均为正。记 $P(s)=\Pr(Y_i\ge0,\ 1\le i\le4)$。按大小排序，由交换对称性和连续性，
$$
 P(s)=24\,\Pr(Y_1\ge Y_2\ge Y_3\ge Y_4\ge0).
$$
令 $D_j=(Y_j-Y_{j+1})/\sqrt{2(1-r)}$（$j=1,2,3$），$D_4=Y_4$。直接计算其相关矩阵
$$
 G=\begin{pmatrix}
 1&-1/2&0&0\\
 -1/2&1&-1/2&0\\
 0&-1/2&1&-w\\
 0&0&-w&1
 \end{pmatrix},
 \qquad w=\sqrt{(1-r)/2}=\cos(\pi/4+s/2).
$$
有 $\det G=(1+3r)/8>0$。把 $D$ 表示成四个单位向量与标准四维高斯向量的内积，这四个向量的 Gram 矩阵就是 $G$。标准高斯的方向在 $S^3$ 上均匀，所以 $\Pr(D_i\ge0\ \forall i)$ 等于这四个内法向量所截球面四面体占 $S^3$ 的体积分数，记作 $F(t)$。

内法向量点积为二面角余弦的相反数。这个四面体恰有三个直二面角，另外三个依次沿一条路径排列，角度为
$$
 (\alpha,\beta,\gamma)=(\pi/3,\pi/3,\pi/4+\pi t/2).
$$
原来的等相关四面体在 $r\ne0$ 时没有直二面角。排序这一步使分类定理的三个直角条件成立。

## 3　体积分数与积分的精确关系

以下独立推导归一化系数。设 $p_r(y)$ 是协方差为 $C$ 的高斯密度。对 $r$ 求导，
$$
 \partial_r p_r=\sum_{i<j}\partial_{y_i}\partial_{y_j}p_r.
$$
例如令 $A=C^{-1}$，两边除以 $p_r$ 都是 $\sum_{i<j}((Ay)_i(Ay)_j-A_{ij})$。在任意紧参数子区间上，特征值一致有正下界，各导数受多项式乘高斯函数控制，可以在积分号下求导。对正象限积分，每个混合偏导给出两坐标置零的边界积分，正号来自两次下端点取值。

六项相同。以第一、二坐标为例，二元边缘在零点的密度为 $1/(2\pi\sqrt{1-r^2})$。另两坐标在前两坐标为零时的条件协方差矩阵，其对角元与非对角元分别为
$$
 1-\frac{2r^2}{1+r},\qquad r-\frac{2r^2}{1+r}.
$$
故条件相关系数 $\rho=r/(1+2r)$。二维标准高斯的方向均匀，两个半平面交出的扇形角为 $\pi-\arccos\rho$，条件正象限概率为该角除以 $2\pi$。乘上 $dr/ds=\cos s=\sqrt{1-r^2}$ 后，
$$
 P'(s)=\frac{3}{2\pi^2}\left(\pi-\arccos\frac{\sin s}{1+2\sin s}\right).
$$
由 $P(0)=1/16$ 和 $P(\pi t)=24F(t)$ 得
$$
 \boxed{F(t)=\frac1{384}+\frac{t-I(t)}{16}} .
$$
这里 $F$ 是排序后一个区域的体积分数。负 $t$ 时积分上下限按原顺序取，上式仍然成立。

## 4　应用分类定理

对有理 $t$，各二面角都是 $\pi$ 的有理倍数，非直角图连通，且 $\gamma$ 为锐角。由 [Hexagon 定理 1.1 和第 2 节的路径表](https://hexagonmath.org/pdf/2612.01491v1#page=4)，在 A、B 下，体积分数要么有理，要么超越。中间角为 $60^\circ$、一端为 $60^\circ$ 时，有理性的充要条件为另一端
$$
 \gamma\in\{36^\circ,45^\circ,60^\circ,72^\circ\}.
$$
代入 $\gamma=(45+90t)^\circ$ 得到四个例外。体积分数与 $I(t)$ 相差有理系数的可逆仿射变换，结论随即成立。表中有理情形由有限反射群给出，故这一方向不使用 A、B。

**单个见证的独立核对。** 当 $t=1/12$，$\gamma=7\pi/24$。设 $\zeta=e^{2\pi i/48}$，自同构 $\zeta\mapsto\zeta^7$ 将 $\cos(7\pi/24)$ 送到 $\cos(\pi/24)$。因此 $\det G$ 的这个共轭为
$$
 \frac34\sin^2(\pi/24)-\frac14<0 .
$$
这里用了 $\sin(\pi/24)<1/2$。故即使不查分类表，直接用定理 1.1 的行列式条件也能排除有理性。

## 5　来源与复核

- [Left to Solve 的历史笔记](https://lefttosolve.com/p/mo-129710/agent.txt)中，@AttaQ 于 2026-12-19 已给出 $t=1/22$ 的条件路线及高斯归一化思路。本文沿用该线索，用等概率排序把整族化为直角链形四面体。没有主张首创或优先权。
- [Hexagon 第 6 节](https://hexagonmath.org/pdf/2612.01491v1#page=9)给出的 A 是[周期单值群轨道界](https://github.com/openai/math/tree/main/preprints/Monodromy-and-algebraic-relations-among-periods-December-11-2026)定理 7.3，B 是[奇数 ζ 值论文](https://github.com/openai/math/tree/main/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026)引理 3.1 的实现结果。ATG 通过 A 进入这项应用。[OpenAI 的形式化范围说明](https://github.com/openai/math/blob/main/lean/docs/382.md)明确排除一般单值群定理。只引用已形式化的 Schanuel 结论不足以完成本题。
- [复核脚本](check_atg.py)符号核对差分矩阵、行列式、条件相关系数和例外参数。另以三维积分独立计算 $F$。具体地，在高斯正象限上写 $y=u x$，$\sum x_j=1,\ u>0$，积分掉径向变量 $u$ 后得到
$$
 F=\frac{1}{2\pi^2\sqrt{\det G}}\int_{x_j\ge0,\ \sum x_j=1}
 (x^\top G^{-1}x)^{-2}\,dx_1dx_2dx_3.
$$
  八个测试点包括四个例外、两个正参数和两个负参数。每轴 80 点求积与第 3 节公式的最大绝对差小于 $3\times10^{-18}$。这些数值仅用于检查归一化，不能判定超越性。

## 6　Lean 中实际使用的积分

为避免把高斯概率的微分公式当作形式化前提，程序直接定义

$$
 V(g)=\frac1{384}+\frac1{4\pi^2}\int_{\pi/4}^g
 \arccos\sqrt{\frac{1-\cos^2 x}{3-4\cos^2 x}}\,dx.
$$

Lean 无条件证明了 $V(\pi/4+\pi t/2)=1/384+(t-I(t))/16$ 及其双向有理性、代数性等价。这里的无条件指积分之间的关系。原题只要找到一个无理值，故还得到无条件等价命题：存在有理数 $1/5<q<3/10$ 使 $V(\pi q)$ 无理。

几何解释可由第 2、3 节和这一恒等式直接得到。也可用球面 Schläfli 公式复核。令 $w=\cos g$，则 $G$ 的顺序主子式依次为 $1,3/4,1/2,(2-3w^2)/4$。角 $g$ 所在棱的两个端点由前两个对偶向量归一化得到。逆 Gram 矩阵给出的夹角余弦为

$$
 \frac{(G^{-1})_{12}}{\sqrt{(G^{-1})_{11}(G^{-1})_{22}}}
 =\sqrt{\frac{1-w^2}{3-4w^2}} .
$$

因此球面体积分数的导数恰为上面被积函数除以 $4\pi^2$。初值由 $1/(16\cdot24)$ 给出。几何分类用于这个具体的函数，程序没有把它声明成公理。

**复现**　使用与[检查记录](verification.txt)一致的 Mathlib 版本，在已构建依赖的项目内执行 `lake env lean -DwarningAsError=true MO129710.lean`。九项公理检查只含 Lean 标准公理。条件定理前的参数 H 必须另外给出。数值脚本还交叉检查了本节的一维积分。

署名 [@xiaopengu114-lang](https://github.com/xiaopengu114-lang)，使用 OpenAI Codex 协助推导与形式化，2026 年 12 月 25 日。

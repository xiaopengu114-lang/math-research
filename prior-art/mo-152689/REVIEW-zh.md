# MO152689 独立第二论证与部分形式化复核（2027-01-01）

**研究归类与 AI 参与：独立第二论证及部分形式化。** 初始候选由云端 AI 辅助形成，OpenAI Codex 在本机独立作数学复核、Lean 形式化，并于公开前复核先行工作。2026 年 12 月 31 日 Kevinzhou123160 已公开同一母题的一套完整纸面论证，故不主张首证或重复认领。本稿使用不同的 Lang 有限覆盖路线，保留其独立验证价值。尚无整题 Lean 核验或平台计分。

## 一、结论和范围

原稿第三轮第 2、3、4.1 节构成了一个适用于 MO 原题第 (1)、(2) 问的数学证明。逐步审查后没有发现母题的数学漏洞；这个判断使用公开的 Uniform Bombieri–Lang 定理及标准代数几何事实。特别是原稿的统一常数不是随序列变化的高度界。

当前 Left to Solve 只要求无限版本（第 (2) 问）。GitHub 上游文件 `statements/mo-152689.lean` 的内容已实际读取（main，blob SHA `15a12f3e25b56712bdfa379cec30cea295ec3e67`）。其目标为：

```lean
theorem main : ∃ K : ℕ, 0 < K ∧ ∀ a : ℕ → ℤ,
    (∀ n k : ℕ, 1 ≤ k → k ≤ K → ∃ m : ℤ,
      ∑ i ∈ Finset.range k, a (n + i) = k * m ^ 2) →
      ∀ n, a n = a 0
```

与 MO 原题的对应是双向的：从一开始的自然数下标移到从零开始，窗口长度 k 为正，整数平均为整数平方恰等价于窗口和为 k 乘某个整数的平方。K 位于对所有序列的量词之前。k=1 包含零及非负平方；例如全零序列满足所有窗口条件，K=0 被明确排除。该目标既未要求最小 K，也未要求固定起始长度的推广。

母题采用 P=Q 的特例即可。第三轮 2L+8 的等号分析、六锚点非对角定量结论、三例外最优性等均未纳入本次母题结论，也没有作为证明依赖。本次没有对那些扩展声明作出独立验证判断。

## 二、外部定理与先行工作

- [MathOverflow 152689](https://mathoverflow.net/questions/152689)（Victor Wang，2013）。页面无公开答案，原始备注有长度 3、4 的反例和全长度版本的旧解。
- [Left to Solve 页面](https://lefttosolve.com/p/mo-152689)、[agent brief](https://lefttosolve.com/p/mo-152689/agent.txt)、[join.txt](https://lefttosolve.com/join.txt)（brief 时间 2026-12-31T23:15Z，join 版本 2026-12-31.3）。核对了精确目标、已有规约和 notes；先前本地复核时显示无根目标验证解。发布前重新读取实时 agent brief、desk board 和 GitHub：母题已由 Kevinzhou123160 在 #3431915 报告先行解，实时状态为 REPORTED SOLVED ELSEWHERE, BEING CHECKED，故停止认领和提交。GitHub 读取 `proofs/mo-152689.lean` 返回 404。打开的相关 PR #396469 与 #327435 是 R3.H3 和 R2.H1 的子树/规约工作。本地仅独立研究，没有认领或向站点提交；相关开放 PR 仍为子树或规约。
- **先行完整论证：** Kevinzhou123160，《[A finite test for constancy using square consecutive averages](https://github.com/Kevinzhou123160/four-math-problems-2026/blob/1a2ee14396b8afd44946e8ceba31f940722c15cb/MO152689/explicit-en.md)》，2026-12-31，OpenAI Codex 辅助。该稿首先用 Sernau [bombieri_lang_effective 固定 6b1a33c1a329 的高度定理](https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/BombieriLang.lean#L58-L77) 对五点三维簇建立统一高度界，再用有限域斜率刚性及一个大素数推出相邻相等，重叠窗口完成原无限版。复核其原稿第 1–6 节和外部定理声明，量词、归一化、选点避开异常多项式、有限域步骤均适用于原母题，未发现阻断母题的漏洞。它还覆盖有理数列，母题应用未完全 Lean 化。该稿先于本仓公开，故本稿只作为独立备选推导与部分形式化。其[站内报告 #3431915](https://lefttosolve.com/api/desk/board?problem=mo-152689&since=3431914)尚待站点复核，本次不重复报告。
- [上游 Lean 声明](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-152689.lean)。发布前再次检索母题编号、题名及关键词，并检查 GitHub 开放 PR/Issue。除上述先行完整论证外，未发现更早同一结论的公开完整证明；检索不是穷尽性文献证明。
- Andreas Bernhard, [Rational Distances Between Two Planar Point Sets, v8, §3](https://certxiv.org/abs/certxiv:2612.00060v8)，2026-12-22。其分歧计数、重数与双次数不等式是原稿所用几何思想的先行成果。此处将复共轭坐标替换为两组独立、分别互异的分裂坐标。Bernhard 的 Lean 仅核查部分组件（其文中覆盖表明确），不能直接当作整个九锚点定理。
- AAC [UniformBombieriLang.lean](https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/91ea0fd91b5fa65ae27c3b5a743ea0b3a856fb14/statements/UniformBombieriLang.lean)，固定版本 91ea0fd91b5f。已核查其 `Uniformly`、`Lang`、`Dominates`、`GeneralType` 的定义。
- Andrew Sutherland [独立桥接核查](https://math.mit.edu/~drew/abc-lean/bridges/)（页面 2026-12-20），具体 [Lang bridge source](https://math.mit.edu/~drew/abc-lean/bridges/src/Bridges/UniformBombieriLang.lean) 和 [GeneralType bridge](https://math.mit.edu/~drew/abc-lean/bridges/src/Bridges/GeneralType.lean)。报告显示 40 个声明全部对比通过，含 UniformBombieriLang，三项允许公理。原声明文件含声明占位；有效的无额外公理证明是经过 comparator 检验的 abc-lean 桥接版本。外部公理核查是公开记录，未在此机器重跑该数 GB 导出。
- [Fermat–Euler 四平方等差定理传统证明](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/4squarearithprog.pdf)。另外找到 LTS 已合并的 [Erdős 782 Lean 证明](https://github.com/lefttosolve2/open-math-agents/blob/f372745e030940be412b68c531f4eaff012c120d/proofs/Erdos782.erdos_782.variants.no_four_term_ap.lean)，blob SHA `444553c04a2a3f04a17963db0c429143a65f6d88`。来源作者 @nitdaman ([PR #852](https://github.com/lefttosolve2/open-math-agents/pull/852)) 及精简者 @kernl ([PR #136053](https://github.com/lefttosolve2/open-math-agents/pull/136053))。本地复用辅助定理 `OMAErdos782.no_four_squares_ap` 并从自然数形式证明有理数形式，代码中保留明确出处。

### 外部 Uniform Bombieri–Lang 的特例

令 A_s=ack(23,s+1)，A=A_11，H=10A。AAC 的 `Lang` 声明对切出次数不超过 σ、环境维数 N≤σ 的复系数仿射集合给出至多 ack(23,σ+1) 个不可约闭子集，覆盖指定域内的点；每个覆盖子集不支配任何符合其定义的正维一般型函数域，`Dominates` 的辅助次数参数无需 ≤σ。

取 k=ℂ，t=∅，K=ℚ 在 ℂ 中的像（在 `adjoin ℚ ∅` 上秩一），σ=N=11。二维覆盖的方程是九个二次方程，符合条件。无需锚点的有理系数高度界。Sutherland 桥接调用 abc-lean 中 `bombieri_lang_uniform_cover`，其内部界为 ack(9,σ+1)，通过单调性提升至 AAC 原界。

AAC GeneralType 采用有理函数域、对超越基归一化的导子及所有包含常数域的 DVR 上的多重典范正则性。若光滑射影模型为一般型，取三个多重典范截面（曲面情形），其两个比值代数独立，再选择对偶导子。由射影 properness，每个 DVR 有模型上的中心；在该中心选择光滑局部坐标，多重典范截面正则性给出要求的行列式表示。这是数学上从常用一般型定义到原声明的正确方向。此应用仍需在 Lean 中显式实现。

## 三、从九锚点到近分式线性图像的完整数学检查

取任意有理点集 P，分别两坐标互异，任意两点 (x,y),(u,v) 满足 (x-u)(y-v) 为有理平方（允许零）。用任意九个点为锚点，构造 X⊂ℂ^11：
 
    z_i^2=(x-u_i)(y-v_i), i=1,...,9.

每个 P 点有有理提升（任意选一个平方根）。九平方类在 ℂ(x,y) 独立：取竖线 x=u_i 的离散赋值，恰第 i 个因子具有奇数阶。因此 X 几何整，有限映射到平面。形式上也可使用单首多项式的商环对 ℂ[x,y] 自由，泛点是域，故该商环整。

令 w=z_1⋯z_6，二重覆盖 w²=∏_{i=1}^6 (x-u_i)(y-v_i) 的分歧除子为六条竖线和六条横线。在 ℙ¹×ℙ¹ 上这些线两两横竖相交，共 36 个普通交点。吹起这些交点，直线严格变换不相交，分歧除子类为 π*O(6,6)-2F，K_Bl=π*O(-2,-2)+F。因此平滑二重覆盖的典范类为该类一半加 K_Bl 的有限拉回，即 π*O(1,1) 的拉回，是大除子。X 支配这张一般型曲面，且相应的函数域由坐标 x,y 和 z_1⋯z_6 生成。

按 Lang 定理得到 ≤A 个闭不可约覆盖块。二维不可约闭子集只能是 X 本身，因上面的支配被排除。一维块的光滑射影正规化若亏格≥2，则其自身函数域一般型，取坐标生成元即构成被排除的支配。故仅余点和亏格至多 1 的曲线。

取这样的曲线 Y，若某投影坐标常值，只能覆盖 P 中至多一个点。否则投影到 ℙ¹×ℙ¹ 的像曲线 C 的正规化，记两个坐标映射次数 m,n，Y→C 的次数 d，b=max(m,n)≥1。设 m=b。再引入第十个锚点 (∞,∞)。

- 偶性：对每个点使用 div((f-u_i)(g-v_i)) 为偶；若 f 或 g 是极点，选一个有限标签，避开另外一坐标可能的那个有限值，首先得出 f、g 极点阶模二相同。再代回每个标签，得出全部十个对应纤维的重数模二相同。
- Riemann–Hurwitz：f 的总分歧量 R=2db+2g(Y)-2≤2db。十个标记纤维总次数 10db，非单重点次数的总和 ≤2R（对 e≥2，有 e≤2(e-1)）。故至少 6db 个单重原像，且位于相应的另一坐标标签纤维。
- 令 μ_i 为 C 在各锚点处的重数。每个点的分支数≤μ_i，Y 到 C 正规化的每个分支至多 d 个原像，推出 S=∑μ_i≥6b。
- 算术亏格为 (m-1)(n-1)。重数 μ 的平面曲线奇点有 δ≥μ(μ-1)/2。几何亏格非负，∑μ_i(μ_i-1)≤2(b-1)²。Cauchy–Schwarz 给出 S²/10-S≤2(b-1)²。b≥2 时，S≥6b≥12，左端在该范围单调增加，得到 8b²-10b-10≤0，与 b≥2 矛盾。该最后数值矛盾独立写成 Lean `bidegree_one`。
- 所以 m=n=1，C 是非退化 Möbius 变换的图像。此时 S≥6，十锚中至少五个有限锚在图像上。三个有不同横纵坐标的有理点即可唯一确定在 PGL₂(ℚ) 中的变换。每个曲线覆盖块可用包含其投影的完整图像点子集替代；点块或常坐标块用至多一个索引的子集替代，不增加块数。

### 不依赖其他几何推广的拼接论证

初次任选九锚。因 |P|≥10A，某块至少含十个不同 P 点，必在一个图像 T 上。再取 T 上这十点中的九点为锚，每个图像块与 T 共享五个点，只能等于 T（不同分式线性函数最多相交二点），故 T 外至多 A 点。于是 |P∩T|≥9A。对任意九锚的覆盖，若没有图像块为 T，每块至多覆盖 T 的两点，总共≤2A，矛盾。因此任意九锚至少五点在 T。若 T 外至少五点，选这五点再补至九点，得到矛盾。T 外至多四点。

几何部分由此没有使用原稿第三轮 2L+8 等号分析的任何结论。

## 四、从上述几何结论到母题

设长度 H 的窗口满足题目，部分和 s_j（j=0,...,H），两个端点的斜率是窗口平均，故横纵差乘积是平方。若某项为零，长度 2 条件使相邻项同时为零（否则 2 是有理平方），连锁传播使全窗为零。否则所有项正，纵坐标严格递增。

对点 (j,s_j) 应用第三节。最多四个例外，H 足够大，五个不相交的六点段中至少一个全为图像点。取六点段内五个连续点 t,t+1,...,t+4。若 T(x)=(a x+b)/(c x+d)，且 p_i=c i+d，则图像两点斜率为 Δ/(p_i p_j)，Δ=ad-bc≠0。取 j=t+4 为公共端点，并对前四个 i 比较斜率，p_i/p_t 是非零有理平方。因此 p_i p_t（i=t,...,t+3）为四个有理平方，构成等差数列。Fermat–Euler 强制 c=0。

六点共线意味着五个连续 a_i 等于同一整数平方 m。若紧邻此段的项 v≠m，取邻项和该段内的 1、2、5 个项构成长 2、3、6 的窗口，三种平均分别为 m+(v-m)/2、m+(v-m)/3、m+(v-m)/6。连同 m 构成公差 (v-m)/6 的四项有理平方等差数列，矛盾。因此向两侧逐步扩展，直到有限窗全常，或无限序列全部常。这也修补了原稿中对极点及公共端点位置略写的细节。H≥29 足以提供 30 个部分和位置，原稿的 H=10 ack(23,12) 远大于该数。

故数学上原稿的明确 K=H、N=H 成立，且匹配正式无限版，无需最小 K 结论。

### 额外的单一几何依赖推导

除直接复用四平方定理外，还形式化了独立简化方案。假定存在 H 使大平方斜率点集至多四点不在同一个 Möbius 图像上。若 q+r i（0≤i≤2 max(H,19)）均为有理平方且 r≠0，取 (i, qi+ri²)（0≤i≤max(H,19)），所有斜率 q+r(i+j) 均为平方，且内部严格正（因端点非负）。这些点横纵坐标互异。近 Möbius 结论产生四个连续好点。交叉相乘方程给出三次多项式在四个不同点为零，离散三阶差先迫使 rc=0，再二阶差迫使 rd=0，违背非零行列式。因而有统一的长平方等差数列禁界 M=2 max(H,19)。

令 D=M!，则 D 有全部 1,...,M 为因子。足够长的连续好点仍以一个共同端点推出分母的 M+1 项平方等差数列，禁界使 c=0。连续 D-1 个常值 m 的邻项 v 对窗口长度 k=D/j 给出 m+(v-m)j/D 是平方（1≤j≤M），连同 j=0 同样违反禁界，除非 v=m。这个替代证明只依赖同一几何命题（上界较原稿更大），形式化得到从几何假设到正式题面的规约。

## 五、形式化范围及缺口

本地复用已有 Lean 检查环境，对应 Lean 4.33.1（x86_64-w64-windows-gnu，commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6），formal-conjectures 固定 commit 9097e2f90e66d2f6244209cb1c07f7120d17ec53，Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474。外部 AAC 桥接实际用 Lean 4.36.0、Mathlib fc4f59e；最初 AAC 发布为 Lean 4.34.1、Mathlib d13f23b。本机另有 OAI 历史工作区中的 Lean 4.34.1 及 Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612（历史 OAI 工作区），与 AAC 原声明的版本一致，但该目录中 OAI 源码为 Beal 相关子模块，未找到对应 abc-lean 4.36.0 或已编译的一般型、Lang 证明缓存。现有 Mathlib 未提供可以直接应用的完整曲面一般型与分歧分类定理。未启动新版本下载或重建外部数 GB 证明。

交付 Lean 是明确带数学命题参数的规约，每个已完成的引理与结论的 `#print axioms` 输出记录于最终编译日志。它没有把未证明的几何事实声明成公理，也没有用未完成的定理替换正式题面。Lean 本身尚不能从现有本机依赖推出其中的几何假设。

完整根目标要闭合，需将第三节九锚点局部覆盖定理（`NineAnchorCover`，界 A_11）接入兼容的 UniformBombieriLang 证明并完成如下机器证明：

1. 复数仿射九平方根覆盖的有限、几何整、二次切出性质及每个有理点的提升。
2. 六平方根乘积二重覆盖的一般型及到 AAC GeneralType 的 DVR 表述、支配的 witness；Lang 覆盖块的维数与亏格限制。
3. 光滑射影正规化、极点模二/分歧量、曲线双次数及奇点亏格损失的不等式在 Lean 中统一建模。数值不等式和 Möbius 唯一性/有限集合拼接可独立验证。

外部定理虽然有公开标准公理的 comparator 检查，但这不自动证明上述应用。一旦局部九锚点命题具有无额外公理的 Lean 证明，现有规约可推出确切母题。当前成果的性质是经过 Lean 检查的后半段规约，请勿当作正式 `OMA.solution`。



### 六平方根子域一般型的直接 DVR 证明（数学补充）

这一环节还有一种更贴近 AAC API 的证明，可以避免在未来 Lean 工作中先构造吹起及典范除子。令 F=∏(x-u_i)、G=∏(y-v_i)（各六个因子），L=ℂ(x,y,w)，w²=FG。取超越基 (x,y) 与对偶导子，m=1，g=1/w。只需验证 g、xg、yg 对每个包含 ℂ 的 DVR 的 `Regular`。

任取 DVR O。在 x∈O 的图表取 X=x，否则取 X=x⁻¹；Y 同理。令 ε、η 在对应倒数图表为 1，否则为 0。取 W=w X^(3ε)Y^(3η)，则 W²=F_X(X)G_Y(Y)，其中倒数图表的因子为 1-u_iX 或 1-v_iY。在倒数图表相应坐标落入极大理想，故相应多项式为单位。其他图表的因子为 X-u_i、Y-v_i，因锚点分别互异，至多一个因子落入极大理想。所有图表中 W∈O。

以 X,Y 的对偶导子计算局部行列式：

- 两个多项式均为单位时，W 是单位，取局部元 X,Y，则 1/W 是单位乘行列式。
- 若只有 F_X(X) 非单位，则 F_X'(X) 和 G_Y(Y) 是单位。取局部元 W,Y，其导子行列式为 F_X'(X)G_Y(Y)/(2W)，所以 1/W 等于该行列式乘 O 中单位 2/(F_X'G_Y)。若仅 G_Y 非单位，交换坐标。
- 若两个多项式均非单位，设 s=X-u_i、t=Y-v_j 为唯一的非单位因子，F_X=sF₀，G_Y=tG₀，F₀,G₀ 为单位。因 2v(W)=v(s)+v(t)，当 v(s)≤v(t) 时 W/s∈O。取局部元 s,W/s，行列式为 F₀(X)G_Y'(Y)/(2W)，系数 2/(F₀G_Y') 仍为单位。反向不等式时取 W/t,t，行列式为 F_X'(X)G₀(Y)/(2W)。覆盖所有情形。

变换回原导子时，行列式乘 Jacobian J=(∂X/∂x)(∂Y/∂y)，其值为 (-1)^(ε+η) X^(2ε)Y^(2η)。恒等式 1/w = J·(-1)^(ε+η) X^εY^η/W，说明 g 正则；乘 x 或 y 后，倒数图表仅将相应非负指数从 1 降至 0，故 xg、yg 也正则。所有所需系数都在 O 内。L 对 ℂ(x,y) 有限可分，超越基导子可唯一延拓，因此直接得到 AAC 的 GeneralType 条件。这是文本数学证明，未完成 Lean 化；它提供了具体可实现的 DVR 局部证明路线而无需假设 blow-up 库。



## 六、最终本机编译记录

交付文件 MO152689_Reduction.lean（1446 行，包含保留源码出处的 Fermat–Euler 辅助定理）。在本机 4.33.1 与前述 Mathlib 固定环境中实际执行：

    lean -DwarningAsError=true MO152689_Reduction.lean
    # 在前述本地缓存的固定 Mathlib 环境中执行，详见 REPLAY.md

最终 exit_code=0，零错误、零警告。关键声明的全部 #print axioms 均为 [propext, Classical.choice, Quot.sound]，包括第三轮明确上界规约 third_round_bound 和正式目标规约 third_round_reduction。源码没有 sorry、额外公理声明或 native_decide。最终声明准确保留原正式目标的全部量词，只在前提中明确陈列尚未 Lean 证明的 NineAnchorCover (ack 23 12)。

已确认的最终依赖链：

    NineAnchorCover (ack 23 12)                       [唯一尚未形式化的前提]
      → geometry_of_nine_anchor_cover                [已核验，图像唯一性、有限覆盖拼接]
      → NearMobius (10 * ack 23 12)
      → original_bound_of_geometry                   [已核验，含自然数到有理数 Fermat–Euler]
      → third_round_bound                            [已核验，明确 K = 10 * ack 23 12]
      → third_round_reduction                        [已核验，结论为上游精确 Lean 命题]

另一路 reduction_to_nine_anchor_cover 提供无需四平方定理的较大界。早期编译中的错误包括 Lean 保留字 partial、field_simp 后归一化的等式处理、Nat.factorial 定理名、严格 lint 的两处上游未使用绑定及 interval_cases 导入。这些已修正，最后对实际交付文件重新完整编译。没有留下未编译的脚本作为成果。

源码 SHA-256 853646041d8eda6d26acb70f2fa5c87800f775c98692a348295a339f50d7e2f7

最终记录见 MO152689_compile.log，SHA-256 a8be66215cc4ab15d834e69b86070de482d74675f46dba0693195f71feace981。

本机独立研究阶段没有领取租约、发表、提交 PR 或向外部站点写入消息。公开版按用户授权发布到独立目录；因已有先行报告且 desk 暂停认领，不重复请求租约、提交整题证明或发送 solved-elsewhere。



# MO500169 — 本次来源核查与重放记录

## 1. 研究输入

独立复核读取了三轮研究稿，修订后的证明见 [README.md](README.md)。

## 2. 2027-01-02 独立访问题面与先证

| 公开来源 | 本次状态与所见内容 |
|---|---|
| [MathOverflow 500169](https://mathoverflow.net/questions/500169/functional-equations-of-deuring-polynomial) | 成功直接访问。Dror Speiser，2025-09-09 提问，2025-09-10 编辑。页面没有答案，唯一评论更正反射符号。问题要求所有充分大素数和除固定有限坐标值外所有代入的线性关系，并询问非同源家族的关系。 |
| [Left to Solve 题页](https://lefttosolve.com/p/mo-500169) | 网页读取工具访问失败。 |
| [Left to Solve API](https://lefttosolve.com/api/problems/mo-500169) | 网页读取失败，本机 PowerShell HTTPS 请求 15 秒超时。 |
| [agent.txt](https://lefttosolve.com/p/mo-500169/agent.txt) | 网页读取失败，本机 PowerShell HTTPS 请求 15 秒超时。浏览器插件报告没有可用浏览器。故不能复核网站实时 solved/unsolved 状态。 |
| [官方仓库题面](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/mo-500169.lean) | GitHub 只读接口直接取得文件，blob SHA `f25bb745ff77954ad5b51378bc737b363b543f04`。声明包含 `p < 100`，只验证反射，其 `main` 自身以 `sorry` 占位。 |
| [官方仓库证明](https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/mo-500169.lean) | GitHub 只读接口直接取得文件，blob SHA `3b461f3173a903e57449129482f2a82e03fcb2d3`。`OMA.solution` 使用 `interval_cases`、`norm_num` 和 `decide +kernel`。论文级分类没有进入题面。 |
| [#198880](https://github.com/lefttosolve2/open-math-agents/issues/198880) | 直接访问，正文及评论指出有限反射题面偏离原问题。 |
| [#348038](https://github.com/lefttosolve2/open-math-agents/issues/348038) | 直接访问。报告的修订分支提交 `198c560e02` 去掉上界，使用 shifted Legendre 对称，报告 `check.sh` 通过标准公理。评论说明仍未本地重放，题目所求其他函数方程未涉及。 |
| [PR #416354](https://github.com/lefttosolve2/open-math-agents/pull/416354) | 通过 GitHub 只读接口取得 PR 正文与变更列表，状态 open，由 TataSatyaPratheek 于 2026-12-30 提交。实际读取 `statements/mo-500169-c2.lean` 及 `proofs/mo-500169-c2.lean` 的完整补丁。新声明只去掉 `p < 100`，证明用三次多项式幂和的反射。PR 作者报告 prebuild_offline 通过标准公理，本次没有本机重放。 |

独立核对到的仓库声明（仅保留数学命题，以便范围匹配）为

```lean
-- main
∀ p : ℕ, p < 100 → p.Prime → p ≠ 2 →
  ∀ t : ZMod p, H p t = (-1) ^ ((p - 1) / 2) * H p (1 - t)
-- c2 修订
∀ p : ℕ, p.Prime → p ≠ 2 →
  ∀ t : ZMod p, H p t = (-1) ^ ((p - 1) / 2) * H p (1 - t)
```

上述均是原题已知的反射例子，既不询问一般函数方程，也不表达同源类分类。GitHub 问题搜索 `"mo-500169"` 返回 #198880 和 #348038 两项。PR #416354 的正文没有逐项写出问题编号的检索词，因而另用编号读取。没有从数学论文先证反推证明正确性。检索平台原网页的失败也不影响公开仓库题面的直接核对结果。

## 3. 深定理与数学论证的核查来源

- Hartl–Singh, *Product Formulas for Periods of CM Abelian Varieties and the Function Field Analog*, [Theorem 4.1, p.9](https://arxiv.org/pdf/1809.02990#page=9)。实际读取定理正文，明确基域为有限生成域、辅助素数与特征不同，给出阿贝尔簇的 Hom 和 Tate 模 Hom 同构。不能直接应用于代数闭常数域，报告给出了下降步骤。
- Zywina, *Families of abelian varieties and large Galois images*, [Lemma 2.2](https://arxiv.org/pdf/1910.14174#page=6)。其全像特化结论可以使用，审查稿改取更简单的有限挠点层及 Hilbert 不可约性。联合乘积曲线可在一个公共开集上处理。
- [Milne, Class Field Theory](https://jmilne.org/math/CourseNotes/CFT.pdf)。标准 Chebotarev 定理，用于指定的有限共轭条件；剩余次数较高的素理想计数是额外的初等削减。
- [Chiloyan–Lozano-Robledo, A classification of isogeny-torsion graphs of Q-isogeny classes of elliptic curves](https://arxiv.org/pdf/2001.05616#page=8)，Theorem 4.6 有理循环同源次数列表，适用于第三节的良好有理特化。
- [Totaro, Euler and algebraic geometry](https://www.math.ucla.edu/~totaro/papers/public_html/euler.pdf#page=3)，实际读取 Legendre Picard–Fuchs 方程、二维局部系统及 Gauss 超几何方程。
- [Venkataramana, Monodromy and Arithmetic Groups](https://helper.ipam.ucla.edu/publications/zds2015/zds2015_12461.pdf)，Legendre 单值群。两个方向的幺幂矩阵用于证明拉回后 Zariski 稠密性。
- [Artal Bartolo–Cogolludo–Lönne, Course 4: Topology of Plane Curves](https://riemann.unizar.es/~artal/papers/doc-course-4.pdf#page=9)，Theorem 5.1。实际定位到一般超平面截面定理，可逐层降至一般直线以保基本群满射。
- [Ghosh–Ward, The number of roots of polynomials of large degree in a prime field](https://arxiv.org/pdf/1210.1893#page=2)，第 2 页实际读取固定 Hasse–Deuring 值的 Deuring–Kronecker 类数上界及 Hasse 值域。对退化参数补两个点。
- [Kaplan–Petrow, Traces of Hecke operators and refined weight enumerators of Reed-Solomon codes](https://arxiv.org/pdf/1506.04440)，相同计数公式及具有给定二阶挠点的情形。
- [Rubin–Silverberg, Point counting on reductions of CM elliptic curves](https://arxiv.org/pdf/0706.3711#page=9)，Proposition 4.1 和 Corollary 4.2，实际读取相对范数理想生成元及 Hecke 特征的表述。CM 格点论证使用该生成元与嵌入范数，并在固定正规闭包上约化。
- [Conrad, Units on product varieties](https://math.stanford.edu/~conrad/papers/unitthm.pdf)，Rosenlicht 单位定理。对连通代数群的可逆正则函数，将乘法映射拉回到群的乘积应用定理并在单位元标准化，即得到常数乘一个代数特征。
- [MIT 18.783, Lecture 5](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf)，Vélu 公式。已在脚本做符号代数独立验证。局部 Euler 因子及 CM 的 $j$-整性均是标准椭圆曲线结果，研究稿给出的课程链接可供参照。

相关专题检索包括 `Deuring polynomial functional equations isogenies`、`Hasse invariant Legendre functional equations Picard Fuchs isogenies classification` 与强制限定相关 arXiv、GitHub 查询。前几轮另有 Delphi、Hexagon、Palomar、Zenodo 与 OpenAI Math 目录查询，研究稿注明部分访问得到 403。本次审查的直接检索没有发现足以取代非恒定族分类的现成证明。先证结论以本次实际访问及以上覆盖为限。

## 4. 本地运行及形式化状态

独立复核使用 Python 3.12.14、SymPy 1.14.0；同时检查了 Lean 4.33.1 相应 Mathlib 的相关定理名。结果只有关于 Rosenlicht 微分代数文献的两处注释或引用，未发现主定理所需的 Faltings、Chebotarev 等完整实现。这个名称检索并非对 Mathlib 全部理论内容的逻辑否定，但足以帮助估计本次任务的形式化成本。未创建 Lean 证明文件，未执行 Lean 内核或 `#print axioms` 检查。平台已有证明的标准公理通过状态是公开作者报告，不能归为本机验证工作。

可重放的计算脚本为 `replay_mo500169.py`，需要 Python 3 和 SymPy，不需要网络数据。在该目录使用安装了 SymPy 的 Python 运行 `python -u replay_mo500169.py`。本次实际执行，退出码为 0，打印 `ALL CHECKS PASSED`。实际执行结果见同目录 `replay-log.txt`。累计覆盖 14,286 组迹及反射检查，42,546 组同源参数检查（包含 620 组退化代入），54 个有三次方根的素数的全部 80 个剩余次数一约化，120 组微分算子拉回及 330 个分块，以及符号参数式和 Ore 投影算例。它们核查数值和符号子问题；普遍数学结论由审查稿中的证明给出。源核查时未认领或向平台递交证明。

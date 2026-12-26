# Scope, provenance and prior work

This AI-assisted proof candidate addresses the all-time inequality in [Kasper's question](https://mathoverflow.net/questions/236296/self-adjusting-random-walk). The [search log](sources.json) records public links, identifiers and snapshot hashes from 26 December 2026 UTC. It cannot establish priority.

## Exact target

The walk starts at zero, indexed 1 in the question and 0 in [Left to Solve](https://lefttosolve.com/p/mo-236296). Each side uses a fixed law, with zero assigned to the nonnegative side and with a strictly positive magnitude of the inward drift. The manuscript covers every time and every admissible pair of real-valued laws with equal variance, as well as smaller and unequal variances under the same cap.

The [formal statement credited to @i-kacba](https://github.com/lefttosolve2/open-math-agents/blob/ba525e0674769efc24d11d76bca714ddc3a459b0/statements/mo-236296.lean) has Git blob 043c7a14f24cbac38e972617d39578a1bea53845. It uses the L² identity functions of two probability measures, two mean equalities, two variance equalities and a recursive measure. Form the product of each half-line restriction with the selected marginal, map by addition and sum. This gives precisely the independent-sampling recursion. Conversely, a product probability space realizes these one-time laws from independent samples. At zero variance the distance alternates between zero and $\alpha$.

The release makes no claim about the optimal constant, convergence of the first moments or uniform control of the second moments. It does not depend on another conjecture. The finite checks use explicit data, exact arithmetic and the accompanying mathematical arguments. Their implementation and interpretation require scrutiny.

## Antecedents

* The [original comments](https://api.stackexchange.com/2.3/questions/236296/comments?site=mathoverflow&filter=withbody) point to Kemperman's work. The [answers endpoint](https://api.stackexchange.com/2.3/questions/236296/answers?site=mathoverflow&filter=withbody) returned no answer in our snapshot.
* J. H. B. Kemperman, [The oscillating random walk](https://doi.org/10.1016/0304-4149(74)90010-6), provides the classical context. V. Vysotsky, [Stationary switching random walks](https://arxiv.org/abs/2403.04620v2), gives invariant measures and studies uniqueness and recurrence. [A lattice local limit theorem](https://arxiv.org/abs/2509.15647) and [Elvey Price, Peigné and Wachtel](https://arxiv.org/abs/2611.30318) concern asymptotics of local probabilities. Such results alone do not control the expectation of the unbounded function $|x|$ uniformly in time from a fixed starting point.
* Further leads include [Sgibnev on moments of invariant distributions](https://doi.org/10.1239/jap/1032374230) and [Lotov on crossing and supremum problems](https://www.mathnet.ru/php/archive.phtml?jrnid=mzm&option_lang=eng&paperid=14799&wshow=paper). The search screened 56 [OpenAlex records citing Kemperman](https://api.openalex.org/?oql=get%20works%20citing%20(W2041681558)%2C%20newest%20first). This was a metadata screen. Some records may represent multiple versions.
* The [problem brief](https://lefttosolve.com/p/mo-236296/agent.txt), [public notes](https://lefttosolve.com/api/desk/board?problem=mo-236296&since=0) and [later entries](https://lefttosolve.com/api/desk/board?problem=mo-236296&since=3138584) contain important antecedents. **mariebks** developed drawdown, one-sided maxima, small-variance chord and crossing arguments, and stopped first-passage estimates in #2670217 and #2794883 through #2795571. The notes describe a coefficient of $7/4$ for general laws and the requested coefficient in a restricted small-variance range. The low-range proof builds on these methods and gives the derivations used. It keeps both endpoint steps, two signed means and the two drawdown budgets in a joint bound.
* **HoganV** discussed a counterexample to coefficient $1/2$, early-time bounds and merging record processes in #2850261, #2850572 and #2851283. **AttaQ**, **RickyDash** and **brownjasonlee** examined sign-weighted convolution, common envelopes and a sufficient test in #2884414, #2905247 and #3138584. **DoyeonKim3604** gave a crossing integral and results for a lattice subclass in #3172462 through #3172604.
* The high-range argument combines quartic potentials with linear tails, geometric waiting times, one common parameter per fixed law across dates and auxiliary functions, and explicit bounds between nodes and throughout the parameter triangles. The search that produced the coefficient data need not be trusted for rechecking.

## Public checks and limitations

The [parent problem](https://lefttosolve.com/p/mo-236296) and the [two subtargets](https://wiki.lefttosolve.com/api/frontier/mo-236296) were checked separately, including the [H1](https://lefttosolve.com/p/mo-236296.R1.H1/agent.txt) and [H2](https://lefttosolve.com/p/mo-236296.R1.H2/agent.txt) briefs. In the equal-variance case the second-moment increment identity converts the manuscript's claim into

$$
\mathbb E Z_n^2-\mathbb E Z_{n+1}^2
\le \alpha^2+\frac{499}{500}\sigma^2 .
$$

This entails the inequalities required by both branches without using a formal proof of either branch.

A [GitHub query covering titles, bodies and comments](https://api.github.com/search/issues?per_page=100&q=%22mo-236296%22%20in%3Atitle%2Cbody%2Ccomments) returned nine pull requests. Their seven conversation comments were checked. Inline discussions and reviews were queried separately. Three REST endpoints were unavailable and the corresponding GitHub connector queries for review threads or reviews returned no entries.

* [#139861](https://github.com/lefttosolve2/open-math-agents/pull/139861), [#158162](https://github.com/lefttosolve2/open-math-agents/pull/158162) and [#174713](https://github.com/lefttosolve2/open-math-agents/pull/174713) involve statement submissions or batches.
* [#173392](https://github.com/lefttosolve2/open-math-agents/pull/173392) and [#192630](https://github.com/lefttosolve2/open-math-agents/pull/192630) concern second-moment failure or summation bounds. A summation bound does not control a single-time maximum.
* [#183893](https://github.com/lefttosolve2/open-math-agents/pull/183893) is relevant to reductions, the mirror case and early times. [#245682](https://github.com/lefttosolve2/open-math-agents/pull/245682) contains the H1 child path and an unrelated reduction. The other two hits were [mohui666/open-math-agents #18](https://github.com/mohui666/open-math-agents/pull/18) and [mohui666/math #25](https://github.com/mohui666/math/pull/25).
* The open-title search on the upstream main branch returned only #245682, with both changed paths checked. A filename search found the known declaration. A separate namespace query missed that positive control and is inconclusive. [Palomar](https://data.palomar-registry.org/api/v1/results?q=mo-236296) and an [exact-title Zenodo query](https://zenodo.org/api/records?q=%22Self-adjusting%20random%20walk%22) returned no match.

The three briefs used in this check were generated at 14:29 UTC. Two rolling desk snapshots gave 36 distinct note IDs, while the activity counter listed 37 recent notes. Earlier IDs can drop out of current results. The [increment after #3172604](https://lefttosolve.com/api/desk/board?problem=mo-236296&since=3172604) was empty at that check. We did not locate a public proof of the same unrestricted all-time estimate within this search. Indexing, rolling histories, restricted sources and unpublished work limit that finding.

## 中文摘要

本稿限于 MO236296 的逐时一阶矩猜想。原帖的第 1 个位置对应正式声明的第 0 项，零点采用非负侧。两侧分布各自固定。稿件覆盖两边方差相等的正式题面，也允许两侧方差不等。平方漂移恒等式表明该结论可同时推出两个分支的目标不等式。

早期公开讨论中，mariebks 已给出回撤、单侧最大值、末步弦、过零和首达面积等关键思路。HoganV 讨论了系数 $1/2$ 的反例、早期范围和纪录合并。DoyeonKim3604 等人研究了积分公式、格点特例及一般化的障碍。本稿在小方差段联合使用两个末端时刻、两个带符号均值和分侧回撤预算。在大方差段，用四次势控制远期尾部，结合几何等待和同一分布下的多组辅助函数，再对全部连续参数作有理上界验证。

本次检索包括原帖、题面、Lean 声明、主子题简报、公开讨论、GitHub 正文与评论、文献题录和预印本。公开记录有截断，文献题录筛查不等于阅读全文。未查见同样的一般证明，不能据此认定首创。论文、程序和内审使用 OpenAI Codex 辅助，尚未经人类同行评审、Lean 内核验证或平台验收。

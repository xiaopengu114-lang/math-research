# OEIS A309027 · Perfect powers among the values of $12c^2+4c+3$

**Full Lean proof of the prime-power conjecture and two research manuscripts · 29 December 2026**

xiaopengu114-lang, with OpenAI Codex. The proof drafts are dated 28 December. The public versions add attribution and verification notes.

For every integer $c$ and integers $y,k\ge2$, we prove $12c^2+4c+3\ne y^k$. This would imply that every term of [A309027](https://oeis.org/A309027) is prime. Composite bases are included. **Whether the polynomial has infinitely many prime values remains open.**

**中文摘要**　两篇研究稿给出同一加强命题的证明，供独立复核。任意整数 $c$ 对应的多项式值都不是真完全幂，底数可以是合数。因此该数列的每一项都是素数。无穷素值问题仍未解决。素数幂母题已单独完成 Lean 核验，平台验收与计分待确认。

## Lean proof / 整题形式化

[External verification request #400723](https://github.com/lefttosolve2/open-math-agents/issues/400723) · [Left to Solve Lean note #3321468](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=3321467) · [Earlier paper note #3316559](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=3316558)

已向 Left to Solve 提交外部核验请求，等待独立复核。请求已公开，平台验收与计分尚未确认。

[Main.lean](lean/Main.lean) · [Reproduction and attribution / 复现说明](lean/) · [Download Lean sources / 下载整题核验包](A309027-Lean.zip) · [Kernel replay / 内核重放](lean/evidence/kernel-replay.txt)

The formal theorem proves the exact prime-power statement for every integer $c$. All eleven proof modules compiled, and the trust-level-zero replay accepted `OMA.solution` with **119,735 declarations and 93,315 theorems**. This proof uses external OpenAI/math imports. The result is locally verified, with independent review pending.

**原题已在本地通过 Lean 核验。** [类型与公理记录](lean/evidence/CheckTarget.log)仅列标准三公理。整题重放包含 119,735 个声明。此前论文包中的 118,491 个声明只核验上游定理。下方论文及其原始附件保留发表时的历史说明。任意合数底数的加强命题尚未形式化。

Lean ZIP SHA-256 `93beed8148baff38801419746f5c88b2de378ba0a8e674f7bc108f8d18670418`

## Research manuscripts / 纸面证明

| Route | English | 中文 | Verification |
| --- | --- | --- | --- |
| Quadratic reciprocity and the cyclic height inequality | [Short proof](A309027-hand.pdf) | [短证明](A309027-hand-zh.pdf) | No finite search required |
| Quadratic forms and classical logarithmic estimates | [Companion proof](A309027-classical.pdf) | [经典对数证明](A309027-classical-zh.pdf) | Exact arithmetic and a finite sieve |

[Download the paper verification package / 下载论文核验包](A309027-verification.zip) · TeX, PDFs, programs, transcripts and checksums

SHA-256 `6415e7c44f35a1780856838b7abcd4e746ebd94b8c1bd4ebb895a4ba9fe2c9a0`

## What to check

1. **Target and signs.** The [catalogue](https://lefttosolve.com/p/oeis-a309027) and [formal statement](https://github.com/lefttosolve2/open-math-agents/blob/d55406a94363a74a2c5d21a41fd2925f7405db4d/statements/oeis-a309027.lean) quantify over all integers $c$. The original question is on [p. 12 of Leung, Momihara and Xiang](https://arxiv.org/pdf/1907.02623#page=12). For $h^2=-2$, put $F_q(a,b)=[h]\big((1+h)(a+bh)^q\big)$, where $[h]$ extracts the coefficient of $h$. If $z^q=A+Bh$ and $B-A=2$ in [the remaining H2](https://github.com/lefttosolve2/open-math-agents/blob/d55406a94363a74a2c5d21a41fd2925f7405db4d/reductions/oeis-a309027.R1.H2.R1.lean#L339-L342), take $a+bh=-\bar z$ for odd $q$. This gives $F_q=2$ and $Y=a^2+2b^2\equiv3\pmod 8$.
2. **Short proof, §§2–6.** Keep the signs in quadratic reciprocity for $q=7,11,13$. For $q\ge17$, put $t=a+(-2/q)b$ using the Legendre symbol. Reduction modulo $q$ gives $2q\mid t-2$. The lift at 2 excludes $t=2$, giving $3Y\ge 2t^2\ge 8(q-1)^2$.
3. **Short proof, §§7–9.** With $H=\log(Y^q)$ the lower bound gives $H>102$. Use [Pullagurla's four-ratio construction, §4.6](https://doi.org/10.5281/zenodo.25649454) and the [OpenAI cyclic inequality](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Beal/Cyclic/Global.lean#L38-L59). Recheck the average over the four original pairs in every embedding, the losses $19/8$ at 2 and $3/8$ at 3, and the case $3\mid Y$. The resulting $H/20<4.9125$ contradicts the lower bound.
4. **Companion, §§4–7.** This route shares the norm descent and avoids the spectral inequality. Check the log branches, the two rounds of [Mignotte–Voutier](https://arxiv.org/abs/2205.08899v3) and [Laurent](https://doi.org/10.4064/aa133-4-3), and the separate case $m=0$. The resulting $q<10^8$ leaves 5,761,409 primes in $[211,10^8)$ for split-prime obstructions. Check every witness. Aggregate counts alone cannot certify the sieve.

## Prior work and attribution / 先行成果

- [JeremyDevs #45710](https://github.com/lefttosolve2/open-math-agents/pull/45710) supplied the statement. [Value-DD #61542](https://github.com/lefttosolve2/open-math-agents/pull/61542) gave the first reduction. [damred #295483](https://github.com/lefttosolve2/open-math-agents/pull/295483) proved the top-level cube case directly using $p+2$.
- [Cameron-Lyons #174323](https://github.com/lefttosolve2/open-math-agents/pull/174323) is the merged batch containing the norm reduction and exponent restrictions. Its original single PR #113277 closed unmerged. We use the parity argument of [lennyRug #228950](https://github.com/lefttosolve2/open-math-agents/pull/228950) for the nested H1 on $Y^2=X^3-72$.
- On 30 November 2026 [thehalvo, note 586912](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=586911) reported a modular exclusion for **arbitrary integer bases greater than one** for all 165 prime exponents from 7 to 997. See the [brief](https://lefttosolve.com/p/oeis-a309027/agent.txt) and [earlier notes on cubes and fifth powers](https://lefttosolve.com/api/desk/board?problem=oeis-a309027&since=585744). Our proofs do not assume the modular calculation. They give alternative arguments in the overlap and address unbounded exponents. We make no priority claim.
- 顶层立方情形已由 damred 证明。本文使用 lennyRug 在嵌套 H1 的奇偶性论证，范数归约对应 Cameron-Lyons 的合并稿。thehalvo 已报告任意底数、素指数 7 至 997 的排除。重合区间内只主张给出替代证明。重点请复核无界指数的处理。

## Reproduce the checks / 复算

Use Python 3.9+ in the extracted directory. The programs use only the standard library. The quick run checks SHA-256, recomputes the smaller certificates and compares normal and optimized runs. The default run also constructs and verifies the entire large sieve in Python.

```sh
python -I -B run_checks.py --quick
python -I -B run_checks.py
```

Optionally compile the included C99 generator, then have Python validate its output independently.

```sh
cc -std=c99 -O3 sieve.c -o sieve
python -I -B run_checks.py --generator ./sieve
```

The included sieve sources are byte-for-byte those used for the saved full C, streamed Python and independent Python computations. The short proof is independent of all these computations. The auxiliary Chinese note `reciprocity.md` documents the extra number-field check. The TeX files use XeLaTeX with Fandol for Chinese and were built with Tectonic.

解压后，快速命令检查清单和小规模证书，省略大筛。第二条命令重建并逐个核查全部大指数证书。也可自行编译 C 源码，再用 Python 复核输出。核验包不含可执行文件。快速检查与全筛均不能代替对论文推导的审阅。

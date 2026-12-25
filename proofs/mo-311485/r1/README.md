# MO 311485 · The three steps in the proposed R1 reduction

[中文说明](#中文说明) · [Proposed reduction by @para1lel](https://github.com/lefttosolve2/open-math-agents/pull/256383) · [Problem](https://lefttosolve.com/p/mo-311485) · [Version 2](https://github.com/xiaopengu114-lang/math-research/tree/9db032bbd959201434f8dffae04a1a6d175eabc9/proofs/mo-311485/v2) · [Verification](verification.txt)

**Status.** H1 and H2 have complete Lean proofs over Mathlib alone. H3 is equivalent to the original universal question. We prove special cases of H3 by applying the two checked OpenAI inputs from v2. The proposed reduction is credited to @para1lel. This is an external compatibility check against its [proposed text](https://github.com/lefttosolve2/open-math-agents/pull/256383/files) at head `b29d67a09ba43fa700f3e016d92cdf0324df110b`. It makes no claim of a merged PR, platform acceptance or points.

| Step | Lean declaration | Precise scope |
| --- | --- | --- |
| H1 | `MO311485.ReductionR1.summable_regularized` | All complex $z,c$, including $z$ a positive integer. Removing at most one exceptional index permits an eventual comparison with a summable rational function. |
| H2 | `MO311485.ReductionR1.partial_fractions` | Every irreducible integer polynomial of degree at least two, for each individual summand. Lagrange interpolation identifies the weights with $1/f'(z)$. Their sum is zero. |
| H3 | `arithmetic_step_iff` in [R1Check.lean](R1Check.lean) | The exact weighted real series agrees with the original positive tail. The equivalence is proved in both directions. |
| H3, partial | `arithmetic_pair`, `h3_reflected`, `h3_array_and_pi` in [R1Arithmetic.lean](R1Arithmetic.lean) | Transcendence for at least one of $f(X)$ and $f(-X)$, the positive result under integral reflection, and the entire signed squarefree array with $\pi$. |

Here the real weighted expression for a polynomial $f$ is denoted $D(f)$. Write $A(f)=D(f)-D(f(-X))$ and $K=\mathbb Q(\pi)$. If $A(f)$ is algebraic over $K$, then **both** weighted values are transcendental over $K$. Indeed one is transcendental by the bilateral theorem, and adding an algebraic difference preserves this property. An integral reflection makes $A(f)$ rational. Theorem `remaining_iff` shows that it suffices to address positive-tail irrationality for polynomials with **transcendental** $A(f)$. The restriction leaves a genuine difficulty. Transcendence of the difference alone cannot identify a particular transcendental summand.

## Reproduce H1 and H2

The [catalog](https://github.com/lefttosolve2/open-math-agents/blob/main/data/catalog.json) referenced [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with [Lean 4.33.1](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lean-toolchain) and [Mathlib `0df444a`](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/lake-manifest.json). In a directory containing these sources and using this Lean and Mathlib environment, prepend the working directory to `LEAN_PATH`. A shell example follows.

```sh
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -j2 -s65536 -DwarningAsError=true -o R1Analytic.olean R1Analytic.lean
lean -j2 -s65536 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false R1Check.lean
```

[R1Analytic.lean](R1Analytic.lean) contains the proofs. [R1Check.lean](R1Check.lean) repeats the three proposed definitions verbatim to test type compatibility. It imports no open-problem stub. The test will work independently of whether that proposal is ultimately adopted. Do not redeclare H1, H2 and H3 in a project which already has the reduction. Use just the proofs and assignments in that case. The recorded run also checked a single file with the full `import Mathlib`, joining `R1Analytic.lean` and `R1Check.lean` after their import lines.

## Reproduce the arithmetic applications

Use the separate **Lean 4.34.1** environment of [the v2 replay](https://github.com/xiaopengu114-lang/math-research/tree/9db032bbd959201434f8dffae04a1a6d175eabc9/proofs/mo-311485/v2#verification). Recompile `R1Analytic.lean` there, then check `R1Arithmetic.lean` with the new directory and v2 build directory on `LEAN_PATH`. Do not mix object files from the two toolchains. If the v2 check uses an overlay, pass `--setup` files with the same Mathlib import paths and the matching module names.

```sh
export LEAN_PATH="$PWD:$V2_BUILD:$LEAN_PATH"
lean -j2 -s65536 -DwarningAsError=true -o R1Analytic.olean R1Analytic.lean
lean -j2 -s65536 -DwarningAsError=true R1Arithmetic.lean
```

## 中文说明

[第 256383 号 PR](https://github.com/lefttosolve2/open-math-agents/pull/256383) 中，@para1lel 提议把原题分成三步。前两步现有独立的 Mathlib 证明，第三步等价于原题。

1. **收敛性。** 对任意复数 $z,c$，考察 $c(1/(n+1-z)-1/(n+1))$ 的实部。若 $z$ 为正整数，Lean 在某一项会使用总定义的除法。证明只在充分大的下标上通分，因此不需要排除这种 $z$。实际代入不可约多项式的根时，分母始终非零。
2. **逐项恒等式。** 基于第一版的拉格朗日插值证明，补上根处权重恰等于 $1/f'(z)$ 的等式。权重和为零，因此减掉的调和项精确抵消。
3. **算术部分。** 用 $D(f)$ 记第三步的加权和。Lean 证明 $D(f)=S_+(f)$。接入第二版后，$D(f)$ 和 $D(f(-X))$ 至少有一个在 $\mathbb Q(\pi)$ 上超越。如果两者之差在该域上代数，则两个都超越。整数反射使差值成为有理数。没有反射时，还不能据此锁定正向和。

两条应用线分别使用不同的 Lean 工具链。第一条只需要 Mathlib。第二条使用第二版复验过的 OpenAI 定理。这里没有提交完整解答，也没有声称取得平台验收。

Proofs and applications by xiaopengu114-lang with OpenAI Codex.

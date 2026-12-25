# MO 311485 · Transcendence of reciprocal polynomial sums

[中文说明](PROOF-zh.md) · [Research note](paper.pdf) · [Lean statements](Results.lean) · [Verification record](verification.txt) · [Original question](https://mathoverflow.net/questions/311485) · [Left to Solve](https://lefttosolve.com/p/mo-311485)

**Version 2 is a partial result on the original question.** Let $f\in\mathbb Z[X]$ be irreducible of degree at least two. The question asks whether the positive tail $S_+(f)$ must be irrational. Here

$$
S_{\pm}(f)=\sum_{k\ge1}\frac1{f(\pm k)},\qquad
B(f)=\sum_{k\in\mathbb Z}\frac1{f(k)},\qquad K=\mathbb Q(\pi)\subset\mathbb C.
$$

The bilateral value is always transcendental over $K$. This forces at least one of the two tails to be transcendental over $K$. If $f(a-k)=f(k)$ for an integer $a$ and every integer $k$, the positive tail is itself transcendental over $K$. This covers every monic irreducible quadratic and every irreducible $g(X^2)$ of degree at least two. For $X^3-2$ the argument still does not decide the positive tail. The coprime-shifts generalization in the original post also remains outside the result.

## An explicit independent family

The following numbers are jointly algebraically independent over $\mathbb Q$.

$$
\pi,\qquad
\left(\sum_{k=1}^\infty\frac{1}{k^{2m}-\varepsilon p}\right)_{
 m\ge1,\ p>1\text{ squarefree},\ \varepsilon\in\{1,-1\}}
$$

All positive integers $m$, all squarefree integers $p>1$ and both signs occur in **one** indexed family. Every finite selection with distinct indices is independent. The Boolean in `Radical.Index` controls the radicand. True gives $k^{2m}-p$ and false gives $k^{2m}+p$. Both use positive integers $k$. In `side` the Boolean instead selects the direction of summation.

The [proof on pages 6 to 8](paper.pdf#page=6) uses the following separation argument. A commutator of algebraic automorphisms fixes roots of unity and all square roots of rationals. On a real radical of degree $2m$ one can arrange a multiplier of order $m$. For distinct squarefree parameters $p,q$ choose a prime dividing exactly one. After swapping the labels if needed, that prime divides $p$ and gives Eisenstein on $X^{2m}-p q^{2m-1}$. This works even when $p,q$ have a common factor. A cyclotomic automorphism then separates opposite signs at the same exponent and parameter. The resulting rational linear functional moves one bilateral sum via OpenAI's discrepancy theorem and fixes the earlier ones.

## Other results

The table uses names in `MO311485.Results`. There is no Schanuel or discrepancy hypothesis on the application theorems in [Results.lean](Results.lean).

| Lean declaration | Statement |
| --- | --- |
| `has_bilateral_sum`, `integer_sum` | The unordered integer sum converges to the finite cotangent expression and is transcendental over $K$. |
| `at_least_one_over_pi`, `at_least_one_orientation`, `reflected_over_pi`, `reflected` | At least one tail is transcendental over $K$ and therefore over $\mathbb Q$. Integral reflection gives transcendence over $K$ and the exact irrationality conclusion of the problem. |
| `monic_quadratic`, `integral_root_sum`, `even_polynomial` | Explicit one-sided specializations. For $AX^2+BX+C$ the sufficient condition is $A\mid B$. |
| `quadratic_over_pi`, `quadratic`, `parameter_two` | For every nonsquare integer $d$, positive or negative, $S_d=S_+(X^2-d)$ is transcendental over $K$ and over $\mathbb Q$. |
| `exact_count`, `density_one` | Exactly $N-\lfloor\sqrt N\rfloor$ parameters $1\le d\le N$ have both irreducibility and transcendence over $K$. |
| `square_class_criterion` | For nonsquare integers $d_i$, the family of $S_{d_i}$ is independent over $K$ exactly when $d_i d_j$ is nonsquare for every $i\ne j$. |
| `squarefree_family`, `primes_and_pi` | All positive squarefree parameters greater than one give an independent family over $K$. The prime-indexed values together with $\pi$ are independent over $\mathbb Q$. |
| `bilateral_discriminants`, `positive_discriminants` | The preceding square-class test with $\Delta_i=B_i^2-4A_i C_i$ classifies all irreducible quadratic bilateral values and, for integral root sums, all positive tails. |
| `simultaneous_orientations` | For distinct discriminant square classes one can choose a direction for each quadratic so that the tails and $\pi$ are jointly independent over $\mathbb Q$, even for infinitely many indices. |
| `bilateral_prime_degrees`, `prime_degree_orientations` | Distinct prime degrees give independent bilateral values and a simultaneous choice of tails. |
| `even_prime_family` | For distinct prime degrees of $g_i$ and irreducible $g_i(X^2)$, all the corresponding positive tails are independent over $K$. |
| `signed_array`, `signed_array_and_pi` | The explicit signed family above, first over $K$ and then together with $\pi$ over $\mathbb Q$. |
| `five_numbers` | The example on page 8 with $\pi$ and denominators $X^4-2$, $X^4+2$, $X^4-6$ and $X^{12}-2$. |

The original pair theorem still appears in [MO311485.lean](MO311485.lean). The identity $R(2)R(8)=R(2)^2-2\pi^2$, for $R(d)=1-2dS_d$, illustrates the difference between individual transcendence and independence. Both $S_2$ and $S_8$ are transcendental over $K$, yet they are algebraically dependent over $K$.

## Proof inputs

[OpenAI's family 382 scope](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md) covers arithmetic tensor geometry, periods and transcendence. We use these two results from the solution modules at `0a7d702ba75db81ba09de7600adeefcd637588c1`.

- [`OAI.NumberTheory.Transcendence.schanuel`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel.lean) supplies the two-variable transcendence degree bound for the short proof of the individual quadratic theorem.
- [`OAI.NumberTheory.Transcendence.Schanuel.exists_derivation_discrepancy_eq`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Schanuel/Discrepancy.lean) supplies the derivations used in the pole and independence arguments.

[ProofInputs.lean](ProofInputs.lean) contains the two direct imports. [Results.lean](Results.lean) assigns the actual proofs to the precise propositions used by the application lemmas. [Audit.lean](Audit.lean) checks the upstream declarations and the application. The test of the unmodified application uses the public proof-term exports described below. No placeholder challenge file is required.

## Verification

The recorded run used **Lean v4.34.1** ([commit](https://github.com/leanprover/lean4/tree/5045d0056413266e57c625dcd7c365b10e377c52)), [Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`](https://github.com/leanprover-community/mathlib4/tree/d13f23b723b8a846827a245b89c10fc7d3f11612), the public exports on [Andrew Sutherland's MIT verification page](https://math.mit.edu/~drew/schanuel/) and the Lean kernel. It reused compiled Mathlib, including 28 supplemental Mathlib modules built at the same revision. The complete upstream OpenAI source repository was not rebuilt locally.

### Reproduce the export check

Use a 64-bit little-endian machine, the pinned Lean distribution with `leanc`, and a built checkout of the Mathlib revision above with its Lake dependencies. The local run used Python 3.12 on Windows. The shell example uses absolute paths. Set `ROOT` to this directory, `MATHLIB` to the checkout, `LEAN_BIN` to the actual toolchain's `bin` directory, `EXPORTS` to a directory containing the following two files, and `BUILD` to a new, empty scratch directory. The scripts make no network requests.

| Download | SHA-256 after decompression |
| --- | --- |
| [Schanuel.solution.ndjson.zst](https://math.mit.edu/~drew/schanuel/exports/Schanuel.solution.ndjson.zst) | `b79c97f7d5e9717965b87f8d491e9661642ddad8f9949be8b7815ecffeb54556` |
| [SchanuelDiscrepancies.solution.ndjson.zst](https://math.mit.edu/~drew/schanuel/exports/SchanuelDiscrepancies.solution.ndjson.zst) | `20719a7cfe5f267dfc5856f0c91e33168684784f7f94d06031997bb006ee3b54` |

```sh
# In the pinned Mathlib checkout, if its cache is not already present
cd "$MATHLIB"
lake exe cache get
python -m pip install orjson==3.13.0 zstandard==0.26.0
python "$ROOT/replay/verify.py" --bin "$LEAN_BIN" --mathlib "$MATHLIB" \
  --exports "$EXPORTS" --build "$BUILD"

# Optional second pass with the standard Lean.Replay on the local application
lake env lean -j2 -s65536 -DwarningAsError=true \
  --run "$ROOT/replay/ReplayLocal.lean" "$BUILD"
```

If any Mathlib modules are built separately, add `--overlay /path/to/extra/lib/lean` to the Python command. This directory should contain only the supplementary `Mathlib/` hierarchy built from the pinned sources. A full Mathlib cache normally needs no overlay. The driver verifies the Lean commit and export hashes. The person running it must supply the specified Mathlib checkout and cache. Logs and intermediate data remain in `BUILD`.

1. [verify.py](replay/verify.py) records names already present in the imported Mathlib environment. [index_export.py](replay/index_export.py) checks the two digests. [pack.py](replay/pack.py) follows dependencies from the two named targets and groups the missing declarations into batches.
2. [rebuild.py](replay/rebuild.py) runs [Recheck.lean](replay/Recheck.lean) on each batch. The reader rejects unsupported declaration kinds and submits each new declaration to `Lean.Kernel.Environment.addDeclCore` with checking enabled. It does not accept new axioms. The recorded run processed 72,524 declarations for Schanuel and 12 more for the discrepancy theorem.
3. In the scratch directory alone, `ProofInputs.lean` imports `CheckedS010` and `CheckedD001`. The two original imports are the only changes to the application source. The driver compiles the application with warnings as errors and compares every `#print axioms` report with the set `{propext, Classical.choice, Quot.sound}`. The hash shown for `ProofInputs.lean` in the log therefore refers to the generated import file. [SHA256SUMS](SHA256SUMS) covers the distributed files.
4. [ReplayLocal.lean](replay/ReplayLocal.lean) starts independently from the checked inputs and Mathlib, then replays the local object-file declarations without importing the application. It rejects new axioms and duplicate names. It reports and omits the compiler-generated `MO311485.Cartwright.P._unsafe_rec`, a nonlogical recursion helper. The mathematical definition and its proofs are included in the replay.

### Using the original imports

An alternative for users with the matching, fully built OpenAI solution modules is to run `lake env python "$ROOT/replay/verify.py" --build "$NEW_BUILD"` in the upstream Lean project with a fresh build directory. Omitting `--exports` retains the two imports as published. The attached record covers the export path only.

## Sources and attribution

- See Section 5, (S1) and (S4) of [Kh. Hessami Pilehrood and T. Hessami Pilehrood (2007)](https://www.impan.pl/shop/en/publication/transaction/download/product/82442) for earlier dichotomies under Schanuel's conjecture. The argument here excludes cancellation for irreducible denominators and treats independence. No priority claim is made.
- [MO311485.lean](MO311485.lean) retains the credit and modification notice for the part adapted from [Bhavik Mehta's Mathlib proof](https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/Analysis/Real/Pi/Irrational.lean). See [LICENSE](LICENSE). The upstream OpenAI proof exports and Mathlib binaries are external dependencies and are not bundled.
- The [paper source](paper.tex) can be typeset with two pdfLaTeX passes in a scratch directory. Then run `python typeset.py raw/paper.pdf finished/paper.pdf` with `pypdf` and `reportlab` installed and both directories present.

Prepared by xiaopengu114-lang with OpenAI Codex. This is a public research note and partial formalization of MO 311485. It does not claim acceptance of a solution by Left to Solve.

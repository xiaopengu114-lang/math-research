# MO 450771 — a triangular variant of Brocard's problem

Research by **[@xiaopengu114-lang](https://github.com/xiaopengu114-lang)** with Codex assistance. Local proof and kernel audit completed on 2027-01-01.

**Result.** For natural numbers \(n,k\),

\[
n!+1 = \frac{k(k+1)}2 \implies n!+1=3.
\]

In particular, the only triangular number of the indicated form is \(2!+1=3\), with \(k=2\). This is the precise statement of [MathOverflow 450771](https://mathoverflow.net/questions/450771/a-variant-of-brocards-problem) and [Left to Solve `mo-450771`](https://lefttosolve.com/p/mo-450771); the natural-number division is exact because consecutive integers have even product.

The root Lean theorem is in [`lean/TriangleMain.lean`](lean/TriangleMain.lean):

```lean
theorem OMA.solution : ∀ n k : ℕ,
  n.factorial + 1 = k * (k + 1) / 2 → n.factorial + 1 = 3 := ...
```

The proof reduces to two consecutive positive coprime integers with product \(2n!/9\), applies the two orientations of the cyclic spectral height inequality, bounds the factorial index by \(10^6\), and excludes the remaining indices with a kernel-checked modular certificate. The boundary \(n=0,1,2\) is checked separately. The final theorem has only `propext`, `Classical.choice`, and `Quot.sound` as dependencies.

## Verification status and request

- Lean 4.34.1 (`5045d0056413266e57c625dcd7c365b10e377c52`), Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- 54 application and previously uncached dependency modules compiled successfully, including 41 finite-certificate parts covering every \(3\le n<10^6\).
- Independent trust-level-zero replay of the full dependency closure checked 120,876 declarations (94,619 theorems) and ended with `Fresh kernel accepted OMA.solution`. See [`verification.txt`](verification.txt) and [`logs/kernel-audit.log`](logs/kernel-audit.log).
- Left to Solve's current checker pins `formal-conjectures` at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1) and accepts a single proof file with its supplied statement import plus Mathlib imports. The proof here uses a multi-module OpenAI/Tariolle dependency graph and Lean 4.34.1. **External verification is requested.** The result has not been accepted or credited by the Left to Solve checker. No points or merged platform proof are claimed.

The requested external review is to rerun the exact root proof and `Audit.lean` with the pinned environment below, then verify the statement against the original question. The public package is reconstructed byte-for-byte after LF normalization. A separate local original package is retained by the author.

## Reproduce the proof

Install Lean **4.34.1** and prepare Mathlib at the exact commit below. `lake exe cache get` can use existing matching caches. Python 3.10+ and Git suffice for the reconstruction script. Building the full OAI graph and the empty-environment audit can take substantial time.

```sh
git clone https://github.com/leanprover-community/mathlib4.git mathlib4
git -C mathlib4 checkout d13f23b723b8a846827a245b89c10fc7d3f11612
# Run lake exe cache get within mathlib4 with the pinned Lean toolchain.
git clone https://github.com/Tariolle/brocard-ramanujan.git tariolle
git -C tariolle checkout 6522ae7557925a0ee732793bb2fca1a327e5e451
python replay.py --mathlib mathlib4 --tariolle tariolle --lean /path/to/lean
```

For reconstruction without compilation:

```sh
python materialize.py --tariolle tariolle --out .replay
```

`materialize.py` reconstructs the application source files using the exact source revision and the recorded deltas, expands the pinned OAI source snapshot in `oai-source.zip`, regenerates the finite certificate from the adapted generator, and checks `source-hashes.json` against every resulting file. The compiler then checks the proof and certificates. The generator is outside Lean's trusted computing base.

To reuse a compatible compiled OAI directory, add `--reuse-oai /path/to/compiled/OAI` to `replay.py`; the fresh kernel audit remains mandatory with a reused cache. The supplied source snapshot has 807 modules from OpenAI/math revision `25d68c071b4859f800ddbe07a3d51f37830104d2` and retains the [upstream Apache 2.0 license](OAI-LICENSE). The two modules missing from the local prior cache were compiled in the recorded run. The original data, source hashes, and exact proof type are unchanged. The public materialization script was actually run and checked all 861 source hashes. The recorded full compile and audit took place in the earlier local environment. [Publication check](PUBLISH-VERIFICATION.txt).

## Prior work and credit

- Santi Spadaro, [A variant of Brocard's Problem](https://mathoverflow.net/questions/450771), July 2023. This is the source question.
- Florent Tariolle, [A Lean Proof of the Brocard–Ramanujan Conjecture](https://arxiv.org/abs/2612.26449), [source commit](https://github.com/Tariolle/brocard-ramanujan/tree/6522ae7557925a0ee732793bb2fca1a327e5e451). The oriented height bridge is used at this exact revision. The application arithmetic and finite-certificate structure adapt Tariolle's Brocard proof to the different factorial relation \(9X(X+1)=2n!\). The upstream repo does not advertise a license, so unchanged files are retrieved from it and adapted files are reconstructed by the necessary line edits in `dependency-deltas.json`.
- [OpenAI/math](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2), cyclic spectral-height proofs, including `Spectral.inequality`, `global_of_spectral`, and `localBridge`. Both mathematical approaches in the report share this base theorem. The source comparison to Tariolle's original OAI pins is in [`source/oai-pinned-blobs.txt`](source/oai-pinned-blobs.txt).
- Kika Zen-U Hotta, [The Brocard–Ramanujan Equation and the Separation of Factorials from Perfect Powers](https://hexagonmath.org/pdf/2612.02559v1), Proposition 4.2 and Lemma 5.1. These give a second route for the main mathematical claim and the analytic estimates for the polygonal extension. Hotta's triangular-factorial theorem concerns \(n!\) itself.
- Rosser and Schoenfeld, [Approximate formulas for some functions of prime numbers](https://projecteuclid.org/journals/illinois-journal-of-mathematics/volume-6/issue-1/Approximate-formulas-for-some-functions-of-prime-numbers/10.1215/ijm/1255631807.pdf), Theorems 9, 10, 18, for explicit bounds used in the extension.

See [`PRIOR-ART.md`](PRIOR-ART.md) for the follow-up search and precise scope comparison. This publication makes no first-priority claim.

## Separate polygonal-number extension

For the polygonal-number equation \(P_r(j)=n!+1\), the range \(3\le r\le n^2\) contains exactly the seven triples

\[
(n,r,j)=(2,3,2),(3,7,2),(4,4,5),(5,4,11),(6,36,7),(7,4,71),(8,24,61).
\]

The independent arithmetic scan checked 114,308,820,503 pairs, and the exact discriminant test left 13 square discriminants, of which 7 have integral indices. For \(n\ge9\), the independent written proof gives

\[
r>n^2\max\{1,(n/10000)^{207n/4001}\}.
\]

This extension relies on Hotta's cited inequalities and exact integer computations and has not been formalized in Lean. Its sources and calculations are separate in [`PROOF-zh.md`](PROOF-zh.md), [`polygon_scan.c`](polygon_scan.c) and [`audit_arithmetic.py`](audit_arithmetic.py).

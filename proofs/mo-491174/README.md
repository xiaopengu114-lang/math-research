# MO 491174 — equidistribution of partial sums of surjective completely additive functions

**Complete external Lean proof, locally compiled 2027-01-02; not yet accepted by Left to Solve.**

For every completely additive surjective function f : positive integers → integers, every modulus q > 1 and every residue r, the partial sums F(j) = sum_{i=1}^j f(i) satisfy natural density 1/q modulo q. The proof also gives the precise infinite-support collision inequality in the official R1.H2.

- Source question: https://mathoverflow.net/questions/491174
- Formal targets: https://lefttosolve.com/p/mo-491174 and https://lefttosolve.com/p/mo-491174.R1.H2
- Prior research note: https://lefttosolve.com/api/desk/board?problem=mo-491174&since=3469016 (note 3469017)
- Final entry point: [Final.lean](Final.lean); [underlying proof](MO491174.lean).
- Actual local [final compiler output](evidence/Final.log), [combined proof compiler output](evidence/MO491174.log), [statement comparison and axiom audit](evidence/audit.log), [successful dependency build](evidence/retry.log).

The exact root type is declared as OMA.S_mo_491174.main, and OMA.R_mo_491174_R1.H2_proved has the official H2 type. The definitions of Balanced and H2 and the root theorem type were checked against the official statement/reduction (exact text comparison ignoring whitespace). These are separate external declarations of the matching definitions, not imports of open statements.

## Verification

Lean 4.37.0 (8ace68f13a4e75a6379035dc8cb6366221ca8c1d), Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. The pinned [Affine Elliott dependency](https://github.com/Vulkin-prog/affine-elliott-lean/tree/0ab1014590b54c25ad1ccee5bb29ad43281ac785) built successfully, with 27,480 Lake jobs and exit 0, after retrying one memory failure with lower concurrency. Both submitted source files compile with exit 0. The base proof has 107 axiom reports and the final entry has 9. The final two target declarations, the registered ordinary Elliott theorem, the fixed-gap theorem and New.grh all report only propext, Classical.choice and Quot.sound. No placeholders or new axioms in the proof files. This is a Lean compiler/axiom check, not a new independent verifier replay.

## Replay

Use the exact pinned Affine Elliott repository and Lean 4.37.0. That project's Mathlib lock must match the commit above. Fetch Mathlib cache if needed (lake exe cache get), then build these two targets:
 
    git clone https://github.com/Vulkin-prog/affine-elliott-lean.git
    cd affine-elliott-lean
    git checkout --detach 0ab1014590b54c25ad1ccee5bb29ad43281ac785
    lake exe cache get
    lake build ElliottSolution AffineElliott.SmallGap

On Windows, low parallelism with LEAN_NUM_THREADS=3 was sufficient after one initial out-of-memory failure. From this proof package, using PowerShell 7 with the absolute dependency checkout and the pinned Lean bin directory:

    ./replay.ps1 -Repo <absolute-path-to-affine-elliott-lean> -Bin <absolute-path-to-Lean-4.37.0-bin> -Mode both

The script compiles MO491174.lean then Final.lean and audits each axiom report. It produces new local logs next to the source, leaving the supplied evidence unchanged. The public source bytes are identical to the locally compiled source; see SHA256SUMS. An adequate-memory host is recommended.

For Unix, the analogous procedure is to expose the dependency's Lean library paths from lake env and this package's directory in LEAN_PATH, then use the pinned lean executable to compile MO491174.lean with -o MO491174.olean, followed by Final.lean with -o Final.olean. Both logs must show exit 0 and solely the three standard axioms. No compiled dependency cache is included.

## Attribution and scope

Prepared by xiaopengu114-lang with OpenAI Codex. Prior reduction R1: https://github.com/lefttosolve2/open-math-agents/pull/146960; finite-support case: https://github.com/lefttosolve2/open-math-agents/pull/267738. Nonpretentious branch uses the registered arbitrary-order ordinary Elliott proof (Pouly, Hexagon 2612.02133v2; Palomar PALOMAR-2026-12-19-000126-v1). The written paper assumes Dirichlet GRH; the actual pinned formal proof imports and uses New.grh, whose three-axiom output is shown in Final.log. The sparse branch separates a p-primary phase from coprime periodic factors, proves uniform contraction, then passes to the ordered averaging limits. The original paper proof draft in Chinese is included for review; its older description of the formalization is superseded by this README and Final.log. This is an external multi-module development. It is not a claim of platform acceptance, awarded points, priority, or human peer review.
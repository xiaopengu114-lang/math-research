import Golden
open NumberField Polynomial OAI.NumberTheory.Vojta
attribute [local instance] FieldOfDefinition.num A245046.HeightData.fieldK
  A245046.HeightData.numberK
namespace A245046

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
/-- A unit times a field square, when integral, is a unit times an integral square. -/
theorem integral_factor (b u : 𝓞 F) (hu : IsUnit u)
    (y : F) (eqn : (b : F) = (u : F)*y^2) :
    ∃ z : 𝓞 F, b = u * z^2 := by
  obtain ⟨w,hw⟩ := hu.exists_left_inv
  have e : (w : F) * (u : F) = 1 := congrArg (fun r : 𝓞 F => (r : F)) hw
  have e' : ((w*b : 𝓞 F) : F) = y^2 := by
    change (w : F) * (b : F) = _
    rw [eqn, ← mul_assoc, e, one_mul]
  have hy : IsIntegral ℤ (y^2) := e' ▸ (w*b).property
  refine ⟨⟨y, IsIntegral.of_pow (by decide : 0 < 2) hy⟩, ?_⟩
  apply Subtype.ext
  exact eqn

theorem contact_twice (b u : 𝓞 F) (hu : IsUnit u)
    (y : F) (eqn : (b : F) = (u : F)*y^2)
    (w : Primes F) (hw : b ∈ w.asIdeal) :
    Ideal.span {b} ≤ w.asIdeal^2 := by
  obtain ⟨z, rfl⟩ := integral_factor b u hu y eqn
  obtain ⟨v,hv⟩ := hu.exists_left_inv
  have e := w.asIdeal.mul_mem_left v hw
  rw [← mul_assoc,hv,one_mul] at e
  have hp : w.asIdeal.IsPrime := inferInstance
  have hz := hp.mem_of_pow_mem 2 e
  exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr
    ((w.asIdeal^2).mul_mem_left u (Ideal.pow_mem_pow hz 2)))

/-- A compatible realization of the unit alpha and of the evaluated polynomial.
The scalar r absorbs denominators. It need not be uniform in t because an
explicit uniform bound on the norm is required separately. -/
def CurvePoint (d : HeightData) (Z : Set d.X) (L : ℝ) (t : ℕ)
    (W : goldenField[X]) : Prop :=
  let H := (t : ℝ) * Real.log phi / 2
  ∃ x : AlgPt d.π, ∃ P : FieldOfDefinition x,
    supp x.val ∉ Z ∧ Module.finrank d.K P.F ≤ 1 ∧
    normalizedLogDiscriminant P.F ≤ L ∧
    W.natDegree * H - L ≤ d.adj x ∧ d.ample x ≤ H + L ∧
    ∃ σ : goldenField →+* P.F, ∃ u b : 𝓞 P.F, ∃ r : P.F,
      IsUnit u ∧ (u : P.F) = σ alpha ∧ b ≠ 0 ∧ (b : P.F) = r^2 * σ (W.eval (alpha^t)) ∧
      (∀ w : Primes P.F, OAI.NumberTheory.Vojta.Hit d.model d.D.support P.desc w → b ∈ w.asIdeal) ∧
      Real.log ((Ideal.span {b}).absNorm : ℝ) / Module.finrank ℚ P.F ≤ W.natDegree * H + 2*L

/-- Only the evaluation of W at powers of alpha enters this geometric input.
No multiplier V, integer k or exponent m occurs here. -/
def CurveGeometry : Prop :=
  ∀ W : goldenField[X], Squarefree W → 0 < W.natDegree → W.eval 0 ≠ 0 →
    ∃ d : HeightData, ∀ Z : Set d.X, d.Exceptional Z →
      ∃ E : Finset ℕ, ∃ L : ℝ, ∀ t : ℕ, W.eval (alpha^t) ≠ 0 → t ∉ E →
        CurvePoint d Z L t W

theorem from_curve_geometry (h : CurveGeometry) : PolynomialModels emb alpha := by
  intro V W hq hd hz m
  obtain ⟨d,hd'⟩ := h W hq hd hz
  refine ⟨d, fun Z hZ => ?_⟩
  obtain ⟨E,L,hl⟩ := hd' Z hZ
  refine ⟨E,L,?_⟩
  intro t k hk he ht
  have hn : (V.eval (alpha^t))^2 * W.eval (alpha^t) ≠ 0 := by
    rw [he]
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ alpha_ne))
      (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hk.ne'))
  have hv : V.eval (alpha^t) ≠ 0 := fun e => hn (by simp [e])
  have hw : W.eval (alpha^t) ≠ 0 := fun e => hn (by simp [e])
  have ew : W.eval (alpha^t) = (alpha^t)^m * ((k : goldenField) / V.eval (alpha^t))^2 := by
    field_simp
    linear_combination he
  obtain ⟨x,P,hx,hr,disc,adj,amp,σ,u,b,r,hu,eu,hb,eb,hit,norm⟩ := hl t hw ht
  refine ⟨x,P,hx,hr,disc,?_,adj,amp⟩
  have conn : (b : P.F) = (((u^t)^m : 𝓞 P.F) : P.F) *
      (r * σ ((k : goldenField) / V.eval (alpha^t)))^2 := by
    change (b : P.F) = ((u : P.F)^t)^m * _
    rw [eb, ew, map_mul, map_pow, map_pow, map_pow, eu]
    ring
  have hnz : Ideal.span {b} ≠ (⊥ : Ideal (𝓞 P.F)) := by simpa using hb
  have hc := count_double d.model d.D.support P.desc _ hnz
    (fun w e => contact_twice b _ ((hu.pow t).pow m) _ conn w (hit w e))
  rw [emb_alpha]
  linarith only [hc, norm]

end A245046
#print axioms A245046.from_curve_geometry

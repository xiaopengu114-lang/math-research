import IntegralModel
open AlgebraicGeometry CategoryTheory NumberField Polynomial OAI.NumberTheory.Vojta
open A245046.Ambient
noncomputable section
namespace A245046.IntegralModel
variable {T : Scheme.{0}} {π : T ⟶ sp goldenField} {A : Type} [CommRing A]

def badSet (M : CountingModel π) (j : sp A ⟶ M.Y) (g : A) : Set T :=
  M.j ⁻¹' (j '' (PrimeSpectrum.zeroLocus {g})ᶜ)ᶜ

theorem bad_closed (M : CountingModel π) (j : sp A ⟶ M.Y) [IsOpenImmersion j] (g : A) :
    IsClosed (badSet M j g) :=
  (j.isOpenMap _ (PrimeSpectrum.isClosed_zeroLocus {g}).isOpen_compl).isClosed_compl.preimage M.j.continuous

def divisor (M : CountingModel π) (j : sp A ⟶ M.Y) (g : A) : T.IdealSheafData :=
  vanishing (badSet M j g)

theorem divisor_support (M : CountingModel π) (j : sp A ⟶ M.Y) [IsOpenImmersion j] (g : A) :
    ((divisor M j g).support : Set T) = badSet M j g := by
  unfold divisor vanishing
  rw [Scheme.IdealSheafData.coe_support_vanishingIdeal]
  exact (bad_closed M j g).closure_eq

def chart_of_eqn (M : CountingModel π) (j : sp A ⟶ M.Y) [IsOpenImmersion j] (g : A) :
    ModelChart M (divisor M j g).support g where
  j := j
  eqn := by
    rw [divisor_support]
    rintro z ⟨x,hx,e⟩
    by_contra hn
    exact hx ⟨z,hn,e.symm⟩

theorem proper_bad (M : CountingModel π) (j : sp A ⟶ M.Y)
    (g : A) (v : A →+* goldenField) (x : sp goldenField ⟶ T)
    (h : spMap v ≫ j = x ≫ M.j) (hv : v g ≠ 0) :
    badSet M j g ≠ Set.univ := by
  intro e
  have hx : supp x ∈ badSet M j g := e.symm ▸ Set.mem_univ _
  apply hx
  refine ⟨supp (spMap v),?_,congrArg (fun u => supp u) h⟩
  intro hz
  have hg : v g ∈ IsLocalRing.maximalIdeal goldenField := hz (Set.mem_singleton g)
  rw [IsLocalRing.maximalIdeal_eq_bot] at hg
  exact hv hg

variable (d : Base)
abbrev curveCut (U : RK[X]) := badSet d.lineModel d.j (X * U)
abbrev surfaceCut (B : ℕ) (a b : Bool) := badSet d.productModel d.chart (boundary B a b)

theorem curve_proper (U : RK[X]) (hu : U ≠ 0) : curveCut d U ≠ Set.univ := by
  have hn := mul_ne_zero (X_ne_zero (R := RK)) hu
  have hx : ∃ z : RK, (X * U).eval z ≠ 0 := by
    by_contra! h
    exact hn (Polynomial.funext fun z => (h z).trans eval_zero.symm)
  obtain ⟨z,hz⟩ := hx
  refine proper_bad d.lineModel d.j (X * U) _ _ (d.eval z) ?_
  intro e
  exact hz (IsFractionRing.injective RK goldenField (e.trans (map_zero incK).symm))

theorem surface_proper (B : ℕ) (hb : 0 < B) (a b : Bool) :
    surfaceCut d B a b ≠ Set.univ := by
  refine proper_bad d.productModel d.chart (boundary B a b) _ _ (evalChart d 1 1) ?_
  intro h
  have eq := congrArg emb h
  have hB : (1 : ℝ) ≤ B := by exact_mod_cast hb
  cases a <;> cases b <;> norm_num [boundary,G,ev,sgn,map_ofNat] at eq <;> linarith

end A245046.IntegralModel
#print axioms A245046.IntegralModel.chart_of_eqn

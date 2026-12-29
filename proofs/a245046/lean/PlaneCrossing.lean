import CurveCrossing
import Jacobian
import Mathlib.RingTheory.RegularLocalRing.Polynomial
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Algebra.Algebra.Tower
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.Algebra.MvPolynomial.Equiv
import OAI.NumberTheory.Transcendence.Geo.Point.Residue
import OAI.NumberTheory.Transcendence.Geo.Proj.UnitOpen

noncomputable section
open AlgebraicGeometry OAI.NumberTheory.Vojta IsLocalRing
open scoped Classical BigOperators
set_option maxHeartbeats 2000000

namespace A245046.PlaneCrossing

/-- A linearly independent family in the cotangent space of a regular local
ring can be lifted to part of a regular system of parameters. -/
theorem crossing_of_independent {R : Type} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} (f : Fin n → maximalIdeal R)
    (hi : LinearIndependent (ResidueField R) (fun j => (maximalIdeal R).toCotangent (f j))) :
    Crossing (Ideal.span {∏ j, (f j : R)}) := by
  let m := maximalIdeal R
  let v := fun j => m.toCotangent (f j)
  have hs : LinearIndepOn (ResidueField R) id (Set.range v) := hi.linearIndepOn_id
  let ι := (hs.extend (Set.subset_univ (Set.range v)))
  let b : Module.Basis ι (ResidueField R) (CotangentSpace R) := Module.Basis.extend hs
  let e : Fin n → ι := fun j => ⟨v j, hs.subset_extend _ ⟨j,rfl⟩⟩
  have he : Function.Injective e := fun _ _ h => hi.injective (congrArg Subtype.val h)
  choose l hl using m.toCotangent_surjective
  let w : ι → m := fun x => if h : x ∈ Set.range e then f h.choose else l (b x)
  have hw (x : ι) : m.toCotangent (w x) = b x := by
    dsimp only [w]
    by_cases h : x ∈ Set.range e
    · rw [dite_eq_left h, show b x = (x : CotangentSpace R) from Module.Basis.extend_apply_self hs x]
      exact congrArg Subtype.val h.choose_spec
    · rw [dite_eq_right h, hl]
  have hwe (j : Fin n) : w (e j) = f j := by
    have h : e j ∈ Set.range e := ⟨j,rfl⟩
    dsimp only [w]
    rw [dite_eq_left h, he h.choose_spec]
  let z : ι → R := fun i => (w i : R)
  have hz : Function.Injective z := by
    intro i j h
    apply b.injective
    calc
      b i = m.toCotangent (w i) := (hw i).symm
      _ = m.toCotangent (w j) := congrArg m.toCotangent (Subtype.ext h)
      _ = b j := hw j
  have hsp : Submodule.span R (Set.range w) = ⊤ := by
    apply (CotangentSpace.span_image_eq_top_iff (R := R)).mp
    rw [← Set.range_comp, show m.toCotangent ∘ w = b from funext hw]
    exact b.span_eq
  have hm : m = Ideal.span (Set.range z) := by
    change m = Submodule.span R (Set.range (m.subtype ∘ w))
    rw [Set.range_comp, ← Submodule.map_span, hsp, Submodule.map_top, Submodule.range_subtype]
  have hf : Finite ι := Module.Finite.finite_basis b
  have hd : ringKrullDim R = (Nat.card ι : WithBot ℕ∞) := by
    have h := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    rw [Module.finrank_eq_nat_card_basis b] at h
    exact h.symm
  refine ⟨ι,hf,z,hz,hm,hd,n,e,he,?_⟩
  congr 1
  congr 1
  exact Finset.prod_congr rfl (fun j _ => congrArg Subtype.val (hwe j).symm)

/-- The unit ideal is the empty product of regular parameters. -/
theorem crossing_top {R : Type} [CommRing R] [IsRegularLocalRing R] : Crossing (⊤ : Ideal R) := by
  let f : Fin 0 → maximalIdeal R := Fin.elim0
  have hi : LinearIndependent (ResidueField R) (fun j => (maximalIdeal R).toCotangent (f j)) :=
    linearIndependent_empty_type
  simpa using (crossing_of_independent f hi)

/-- Crossing is invariant under a ring isomorphism of local rings. -/
theorem crossing_map_ringEquiv {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) {I : Ideal R} (h : Crossing I) :
    Crossing (I.map e.toRingHom) := by
  obtain ⟨ι,hι,z,hz,hm,hd,n,i,hi,hI⟩ := h
  refine ⟨ι,hι,e ∘ z,e.injective.comp hz,?_,?_,n,i,hi,?_⟩
  · rw [← IsLocalRing.map_ringEquiv_maximalIdeal e, hm, Ideal.map_span, Set.range_comp]
  · exact (ringKrullDim_eq_of_ringEquiv e).symm.trans hd
  · rw [hI, Ideal.map_span, Set.image_singleton, map_prod]
    rfl

theorem crossing_map_ringEquiv_iff {R S : Type} [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) (I : Ideal R) :
    Crossing (I.map e.toRingHom) ↔ Crossing I := by
  refine ⟨fun h => ?_, crossing_map_ringEquiv e⟩
  have h' := crossing_map_ringEquiv e.symm h
  have he : (I.map e.toRingHom).map e.symm.toRingHom = I := Ideal.map_of_equiv e
  rwa [he] at h'

theorem radical_map_ringEquiv_iff {R S : Type} [CommRing R] [CommRing S]
    (e : R ≃+* S) (I : Ideal R) : (I.map e.toRingHom).IsRadical ↔ I.IsRadical := by
  constructor
  · intro h
    have hc := h.comap e.toRingHom
    have he : (I.map e.toRingHom).comap e.toRingHom = I :=
      Ideal.comap_map_of_bijective e.toRingHom e.bijective
    rwa [he] at hc
  · intro h
    have he : I.map e.toRingHom = I.comap e.symm.toRingHom := Ideal.map_comap_of_equiv e
    rw [he]
    exact h.comap _

section RawChart

variable {A : Type} [CommRing A] {Y : Scheme.{0}}
local instance (y : sp A) : y.asIdeal.IsPrime := y.isPrime

/-- On an open affine chart, an equation up to a unit has the same principal
ideal in the stalk as its affine coordinate polynomial. Both the crossings
and radical predicates therefore transport across the chart. -/
theorem raw_chart_iff (j : sp A ⟶ Y) [IsOpenImmersion j] (s : Y.Raw) (h : A)
    (eqn : ∃ u : (sp A).Rawˣ, u.val * j.rawMap s = Sp.raw h) (y : sp A) :
    (Crossing (Ideal.span {s (j y)}) ↔
        Crossing (Ideal.span {algebraMap A (Localization.AtPrime y.asIdeal) h})) ∧
      ((Ideal.span {s (j y)}).IsRadical ↔
        (Ideal.span {algebraMap A (Localization.AtPrime y.asIdeal) h}).IsRadical) := by
  obtain ⟨u,hu⟩ := eqn
  let e : Y.Os (j y) ≃+* Localization.AtPrime y.asIdeal :=
    (RingEquiv.ofBijective (j.mapOs y) (j.bijective_mapOs y)).trans (Sp.osEquiv y)
  have ey := congrFun hu y
  change u.val y * j.mapOs y (s (j y)) = Sp.raw h y at ey
  have he : Sp.osEquiv y (u.val y) * e (s (j y)) =
      algebraMap A (Localization.AtPrime y.asIdeal) h := by
    change Sp.osEquiv y (u.val y) * Sp.osEquiv y (j.mapOs y (s (j y))) = _
    rw [← map_mul, ey, Sp.osEquiv_raw]
  have hu' : IsUnit (Sp.osEquiv y (u.val y)) :=
    (u.isUnit.map (Pi.evalRingHom _ y)).map (Sp.osEquiv y).toRingHom
  have hmap : (Ideal.span {s (j y)}).map e.toRingHom =
      Ideal.span {algebraMap A (Localization.AtPrime y.asIdeal) h} := by
    rw [Ideal.map_span, Set.image_singleton]
    change Ideal.span {e (s (j y))} = _
    rw [← Ideal.span_singleton_mul_left_unit hu' (e (s (j y))), he]
  exact ⟨by rw [← hmap]; exact (crossing_map_ringEquiv_iff e _).symm,
    by rw [← hmap]; exact (radical_map_ringEquiv_iff e _).symm⟩

/-- The two stalk properties of a unit-equivalent affine equation hold
throughout an open chart if they hold for the affine polynomial. -/
theorem raw_chart_crossing (j : sp A ⟶ Y) [IsOpenImmersion j] (s : Y.Raw) (h : A)
    (eqn : ∃ u : (sp A).Rawˣ, u.val * j.rawMap s = Sp.raw h)
    (hc : ∀ (p : Ideal A) [p.IsPrime], Crossing (Ideal.span {algebraMap A (Localization.AtPrime p) h}))
    (hr : (Ideal.span {h}).IsRadical) :
    ∀ x ∈ Set.range j, Crossing (Ideal.span {s x}) ∧ (Ideal.span {s x}).IsRadical := by
  rintro x ⟨y,rfl⟩
  have hmap := IsLocalization.map_radical y.asIdeal.primeCompl (Localization.AtPrime y.asIdeal)
    (Ideal.span {h})
  rw [hr.radical, Ideal.map_span, Set.image_singleton] at hmap
  have hr' : (Ideal.span {algebraMap A (Localization.AtPrime y.asIdeal) h}).IsRadical :=
    Ideal.radical_eq_iff.mp hmap.symm
  have hiff := raw_chart_iff j s h eqn y
  exact ⟨hiff.1.mpr (hc y.asIdeal), hiff.2.mpr hr'⟩

end RawChart

section Tangent

variable {R : Type} [CommRing R] [IsLocalRing R] {τ : Type}

/-- A first-order lift of the residue map gives a linear map on the cotangent
space, because the product of any two elements in the maximal ideal has
vanishing first-order part. -/
def cotangentFromLift
    (T : R →+* TrivSqZeroExt (ResidueField R) (τ → ResidueField R))
    (h : ∀ r, (T r).fst = residue R r) :
    CotangentSpace R →ₗ[ResidueField R] (τ → ResidueField R) := by
  let l : maximalIdeal R →ₗ[R] (τ → ResidueField R) :=
    { toFun := fun x => (T x).snd
      map_add' := fun x y => by simp [map_add]
      map_smul' := fun r x => by
        have hx : residue R x = 0 := (residue_eq_zero_iff (x:R)).mpr x.property
        change (T (r * (x:R))).snd = (residue R r) • (T x).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, h, h, hx]
        simp }
  have hz (x y : maximalIdeal R) : l (x*y) = 0 := by
    have hx : residue R x = 0 := (residue_eq_zero_iff (x:R)).mpr x.property
    have hy : residue R y = 0 := (residue_eq_zero_iff (y:R)).mpr y.property
    change (T ((x:R)*(y:R))).snd = 0
    rw [map_mul, TrivSqZeroExt.snd_mul, h, h, hx, hy]
    simp
  exact LinearMap.extendScalarsOfSurjective (residue_surjective (R := R))
    (Ideal.Cotangent.lift l hz)

theorem cotangentFromLift_apply
    (T : R →+* TrivSqZeroExt (ResidueField R) (τ → ResidueField R))
    (h : ∀ r, (T r).fst = residue R r) (x : maximalIdeal R) :
    cotangentFromLift T h ((maximalIdeal R).toCotangent x) = (T x).snd := by
  rfl

end Tangent

section Prime

variable {K : Type} [Field K] {σ : Type} (p : Ideal (MvPolynomial σ K)) [p.IsPrime]

abbrev Loc := Localization.AtPrime p
abbrev κ := ResidueField (Loc p)
abbrev ρ : MvPolynomial σ K →+* κ p := (residue (Loc p)).comp (algebraMap _ _)

/-- First-order Taylor evaluation of a polynomial at the prime residue field. -/
def polynomialTangent : MvPolynomial σ K →+* TrivSqZeroExt (κ p) (σ → κ p) where
  toFun f := ⟨ρ p f, fun i => ρ p (MvPolynomial.pderiv i f)⟩
  map_one' := by ext i <;> simp
  map_zero' := by ext i <;> simp
  map_add' := by
    intro f g
    apply TrivSqZeroExt.ext
    · change ρ p (f+g) = ρ p f + ρ p g
      exact map_add _ _ _
    · funext i
      change ρ p (MvPolynomial.pderiv i (f+g)) =
        ρ p (MvPolynomial.pderiv i f) + ρ p (MvPolynomial.pderiv i g)
      simp
  map_mul' := by
    intro f g
    apply TrivSqZeroExt.ext
    · change ρ p (f*g) = ρ p f * ρ p g
      exact map_mul _ _ _
    · funext i
      let df : TrivSqZeroExt (κ p) (σ → κ p) := ⟨ρ p f, fun i => ρ p (MvPolynomial.pderiv i f)⟩
      let dg : TrivSqZeroExt (κ p) (σ → κ p) := ⟨ρ p g, fun i => ρ p (MvPolynomial.pderiv i g)⟩
      change ρ p (MvPolynomial.pderiv i (f*g)) = (df * dg).snd i
      rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
      change ρ p (MvPolynomial.pderiv i (f*g)) =
        ρ p f * ρ p (MvPolynomial.pderiv i g) + ρ p g * ρ p (MvPolynomial.pderiv i f)
      rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul]
      ring

theorem tangent_units (s : p.primeCompl) : IsUnit (polynomialTangent p s) := by
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
  change IsUnit (ρ p s)
  exact (IsLocalization.map_units (Loc p) s).map (residue (Loc p))

/-- The Taylor map localizes at every prime, including the non-closed primes. -/
def localizedTangent : Loc p →+* TrivSqZeroExt (κ p) (σ → κ p) :=
  IsLocalization.lift (tangent_units p)

theorem localizedTangent_fst (x : Loc p) : (localizedTangent p x).fst = residue (Loc p) x := by
  have h : (TrivSqZeroExt.fstHom (κ p) (κ p) (σ → κ p)).toRingHom.comp (localizedTangent p)
      = residue (Loc p) := by
    apply IsLocalization.ringHom_ext p.primeCompl
    apply RingHom.ext
    intro f
    change (localizedTangent p (algebraMap (MvPolynomial σ K) (Loc p) f)).fst = ρ p f
    rw [localizedTangent, IsLocalization.lift_eq]
    rfl
  exact RingHom.congr_fun h x

/-- The gradient at the prime residue field is a linear image of the local
cotangent space. -/
def gradient : CotangentSpace (Loc p) →ₗ[κ p] (σ → κ p) :=
  cotangentFromLift (localizedTangent p) (localizedTangent_fst p)

def atPrime (f : p) : maximalIdeal (Loc p) :=
  ⟨algebraMap (MvPolynomial σ K) (Loc p) f, by
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.mem_map_of_mem _ f.property⟩

theorem gradient_atPrime (f : p) (i : σ) :
    gradient p ((maximalIdeal (Loc p)).toCotangent (atPrime p f)) i =
      ρ p (MvPolynomial.pderiv i f) := by
  unfold gradient
  rw [cotangentFromLift_apply]
  change (localizedTangent p (algebraMap (MvPolynomial σ K) (Loc p) f)).snd i = _
  rw [localizedTangent, IsLocalization.lift_eq]
  rfl

/-- The nondegenerate-Jacobian criterion for a product of local equations in
affine space. No maximality hypothesis on `p` is required. -/
theorem crossing_of_gradient [Finite σ] {n : ℕ} (f : Fin n → p)
    (hi : LinearIndependent (κ p) (fun j i => ρ p (MvPolynomial.pderiv i (f j)))) :
    Crossing (Ideal.span {∏ j, algebraMap (MvPolynomial σ K) (Loc p) (f j)}) := by
  let v := fun j => (maximalIdeal (Loc p)).toCotangent (atPrime p (f j))
  have h : LinearIndependent (κ p) (fun j => gradient p (v j)) := by
    convert hi using 1
    funext j i
    exact gradient_atPrime p (f j) i
  have hv : LinearIndependent (κ p) v := h.of_comp _
  exact crossing_of_independent (fun j => atPrime p (f j)) hv

theorem rho_zero_iff (f : MvPolynomial σ K) : ρ p f = 0 ↔ f ∈ p := by
  change residue (Loc p) (algebraMap (MvPolynomial σ K) (Loc p) f) = 0 ↔ f ∈ p
  rw [residue_eq_zero_iff, ← Ideal.mem_under, Localization.AtPrime.under_maximalIdeal]

theorem unit_atPrime (f : MvPolynomial σ K) (hf : f ∉ p) :
    IsUnit (algebraMap (MvPolynomial σ K) (Loc p) f) :=
  IsLocalization.map_units (Loc p) (⟨f,hf⟩ : p.primeCompl)

/-- Only the equations through the prime contribute a local parameter. Unit
factors can be omitted from the product without changing the local ideal. -/
theorem crossing_of_active_gradients [Finite σ] {J : Type} [Fintype J]
    (f : J → MvPolynomial σ K)
    (hi : LinearIndependent (κ p)
      (fun (j : {j : J // f j ∈ p}) i => ρ p (MvPolynomial.pderiv i (f j)))) :
    Crossing (Ideal.span {∏ j, algebraMap (MvPolynomial σ K) (Loc p) (f j)}) := by
  classical
  let S := {j : J // f j ∈ p}
  let e : Fin (Fintype.card S) ≃ S := (Fintype.equivFin S).symm
  let g : Fin (Fintype.card S) → p := fun i => ⟨f (e i), (e i).property⟩
  have hi' : LinearIndependent (κ p) (fun j i => ρ p (MvPolynomial.pderiv i (g j))) :=
    hi.comp e e.injective
  have hc := crossing_of_gradient p g hi'
  have he : (∏ j, algebraMap (MvPolynomial σ K) (Loc p) (g j)) =
      ∏ j : S, algebraMap (MvPolynomial σ K) (Loc p) (f j) :=
    Fintype.prod_equiv e _ _ (fun _ => rfl)
  rw [he] at hc
  let u := ∏ j : {j : J // f j ∉ p}, algebraMap (MvPolynomial σ K) (Loc p) (f j)
  have hu : IsUnit u := IsUnit.prod_univ_iff.mpr (fun j => unit_atPrime p (f j) j.property)
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun j => f j ∈ p)
    (fun j => algebraMap (MvPolynomial σ K) (Loc p) (f j))]
  rw [Ideal.span_singleton_mul_right_unit hu]
  exact hc

/-- Independent active gradients at every prime force the global product to be
squarefree. A repeated factor would make one active gradient zero; a common
factor of two equations would make their gradients proportional. -/
theorem squarefree_of_active_gradients [Finite σ] {J : Type} [Fintype J]
    (f : J → MvPolynomial σ K)
    (h : ∀ (q : Ideal (MvPolynomial σ K)) [q.IsPrime], LinearIndependent (κ q)
      (fun (j : {j : J // f j ∈ q}) i => ρ q (MvPolynomial.pderiv i (f j)))) :
    Squarefree (∏ j, f j) := by
  classical
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hij
    change IsRelPrime (f i) (f j)
    intro d hdi hdj
    by_contra hdu
    obtain ⟨q,hq,hqI⟩ := Ideal.exists_le_maximal (Ideal.span {d}) (Ideal.span_singleton_ne_top hdu)
    haveI : q.IsMaximal := hq
    have hdp : d ∈ q := hqI (Ideal.mem_span_singleton_self d)
    have hd0 := (rho_zero_iff q d).mpr hdp
    obtain ⟨u,hu⟩ := hdi
    obtain ⟨v,hv⟩ := hdj
    have hip : f i ∈ q := by rw [hu]; exact q.mul_mem_right _ hdp
    have hjp : f j ∈ q := by rw [hv]; exact q.mul_mem_right _ hdp
    let I : {j : J // f j ∈ q} := ⟨i,hip⟩
    let J' : {j : J // f j ∈ q} := ⟨j,hjp⟩
    let g : {j : J // f j ∈ q} → σ → κ q :=
      fun j k => ρ q (MvPolynomial.pderiv k (f j))
    let dg : σ → κ q := fun k => ρ q (MvPolynomial.pderiv k d)
    have eqI : g I = ρ q u • dg := by
      funext k
      change ρ q (MvPolynomial.pderiv k (f i)) = ρ q u * ρ q (MvPolynomial.pderiv k d)
      rw [hu, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hd0, zero_mul, add_zero,mul_comm]
    have eqJ : g J' = ρ q v • dg := by
      funext k
      change ρ q (MvPolynomial.pderiv k (f j)) = ρ q v * ρ q (MvPolynomial.pderiv k d)
      rw [hv, MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, hd0, zero_mul, add_zero,mul_comm]
    have li : LinearIndependent (κ q) g := h q
    have hv0 : ρ q v ≠ 0 := by
      intro e
      exact li.ne_zero J' (by rw [eqJ,e,zero_smul])
    have he : ρ q v • g I = ρ q u • g J' := by
      rw [eqI,eqJ,smul_smul,smul_smul,mul_comm (ρ q v)]
    have eq := li.eq_of_smul_apply_eq_smul_apply _ _ I J' hv0 he
    exact hij (congrArg Subtype.val eq)
  · intro j _
    intro d hd
    by_contra hdu
    obtain ⟨q,hq,hqI⟩ := Ideal.exists_le_maximal (Ideal.span {d}) (Ideal.span_singleton_ne_top hdu)
    haveI : q.IsMaximal := hq
    have hdp : d ∈ q := hqI (Ideal.mem_span_singleton_self d)
    have hd0 := (rho_zero_iff q d).mpr hdp
    obtain ⟨u,hu⟩ := hd
    have hjp : f j ∈ q := by rw [hu]; exact q.mul_mem_right _ (q.mul_mem_right _ hdp)
    have hn := (h q).ne_zero ⟨j,hjp⟩
    apply hn
    funext k
    change ρ q (MvPolynomial.pderiv k (f j)) = 0
    rw [hu]
    simp only [MvPolynomial.pderiv_mul,map_add,map_mul,hd0,mul_zero,zero_mul,zero_add,add_zero]

end Prime

section ThreeFactors

/-- The vectors of the vanishing equations among two axes and one further
equation are independent if the latter has nonzero derivative along at least
one coordinate whose axis is absent from the boundary at that point. -/
theorem active_three_independent {F : Type} [Field F] (x y g dx dy : F)
    (h : g = 0 → (x ≠ 0 ∧ dx ≠ 0) ∨ (y ≠ 0 ∧ dy ≠ 0)) :
    LinearIndependent F
      (fun (j : {j : Fin 3 // (![x,y,g] : Fin 3 → F) j = 0}) =>
        (![![1,0],![0,1],![dx,dy]] : Fin 3 → Fin 2 → F) j) := by
  classical
  let P : Fin 3 → F := ![x,y,g]
  let V : Fin 3 → Fin 2 → F := ![![1,0],![0,1],![dx,dy]]
  change LinearIndependent F (fun j : {j : Fin 3 // P j = 0} => V j)
  apply Fintype.linearIndependent_iff.mpr
  intro r hr j
  let t : Fin 3 → F := fun j => if h : P j = 0 then r ⟨j,h⟩ else 0
  have hz (j : Fin 3) (hj : P j ≠ 0) : t j = 0 := by
    dsimp only [t]; rw [dite_eq_right hj]
  have hsum : (∑ j : Fin 3, t j • V j) = 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j => P j = 0)]
    have hactive : (∑ j : {j : Fin 3 // P j = 0}, t j • V j) = 0 := by
      convert hr using 1
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [t]
      rw [dite_eq_left i.property]
    have hunit : (∑ j : {j : Fin 3 // P j ≠ 0}, t j • V j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [hz i i.property, zero_smul]
    rw [hactive,hunit,add_zero]
  have h0 : t 0 + t 2 * dx = 0 := by
    have z := congrFun hsum 0
    rw [Fin.sum_univ_three] at z
    change t 0 * 1 + t 1 * 0 + t 2 * dx = 0 at z
    simpa using z
  have h1 : t 1 + t 2 * dy = 0 := by
    have z := congrFun hsum 1
    rw [Fin.sum_univ_three] at z
    change t 0 * 0 + t 1 * 1 + t 2 * dy = 0 at z
    simpa using z
  have ht2 : t 2 = 0 := by
    by_cases hg : g = 0
    · rcases h hg with ⟨hx,hdx⟩ | ⟨hy,hdy⟩
      · have e := hz 0 hx
        rw [e,zero_add] at h0
        exact (mul_eq_zero.mp h0).resolve_right hdx
      · have e := hz 1 hy
        rw [e,zero_add] at h1
        exact (mul_eq_zero.mp h1).resolve_right hdy
    · exact hz 2 hg
  have ht0 : t 0 = 0 := by simpa [ht2] using h0
  have ht1 : t 1 = 0 := by simpa [ht2] using h1
  have ht (k : Fin 3) : t k = 0 := by fin_cases k <;> assumption
  have h' := ht j.val
  dsimp only [t] at h'
  rwa [dite_eq_left j.property] at h'

variable {K : Type} [Field K] [CharZero K]

/-- The toric curve on one affine chart. -/
def planeG (a b c : K) : MvPolynomial (Fin 2) K :=
  (MvPolynomial.X 0 ^ 2 - MvPolynomial.C a) *
    (MvPolynomial.X 1 ^ 2 - MvPolynomial.C b) -
    MvPolynomial.C c * MvPolynomial.X 0 * MvPolynomial.X 1

/-- The three boundary equations on the chart. -/
def planeFactors (a b c : K) : Fin 3 → MvPolynomial (Fin 2) K :=
  ![MvPolynomial.X 0,MvPolynomial.X 1,planeG a b c]

/-- At every prime, all boundary factors which vanish have independent
gradients. The transverse intersection and torus smoothness computations are
the residue-field identities proved in `Jacobian.regular_equation`. -/
theorem plane_active_gradients (a b c : K) (ha : a^2 = 1) (hb : b^2 = 1)
    (hc : c ≠ 0) (hd : c^4 ≠ 256) (p : Ideal (MvPolynomial (Fin 2) K)) [p.IsPrime] :
    LinearIndependent (κ p)
      (fun (j : {j : Fin 3 // planeFactors a b c j ∈ p}) i =>
        ρ p (MvPolynomial.pderiv i (planeFactors a b c j))) := by
  let hC : K →+* κ p := (ρ p).comp MvPolynomial.C
  letI : CharZero (κ p) := charZero_of_injective_ringHom hC.injective
  let x := ρ p (MvPolynomial.X (0 : Fin 2))
  let y := ρ p (MvPolynomial.X (1 : Fin 2))
  let g := Jacobian.equation (hC a) (hC b) (hC c) x y
  let dx := Jacobian.dx (hC a) (hC b) (hC c) x y
  let dy := Jacobian.dy (hC a) (hC b) (hC c) x y
  have ha' : (hC a)^2 = 1 := by rw [← map_pow,ha,map_one]
  have hb' : (hC b)^2 = 1 := by rw [← map_pow,hb,map_one]
  have hc' : hC c ≠ 0 := (map_ne_zero hC).mpr hc
  have hd' : (hC c)^4 ≠ 256 := by
    intro e
    apply hd (hC.injective ?_)
    rw [map_pow,map_ofNat]
    exact e
  have h : g = 0 → (x ≠ 0 ∧ dx ≠ 0) ∨ (y ≠ 0 ∧ dy ≠ 0) := by
    intro hg
    obtain ⟨hx,hy,hn⟩ := Jacobian.regular_equation ha' hb' hc' hd' hg
    by_cases x0 : x = 0
    · exact Or.inr (hx x0)
    by_cases y0 : y = 0
    · exact Or.inl (hy y0)
    rcases hn with hn | hn
    · exact Or.inl ⟨x0,hn⟩
    · exact Or.inr ⟨y0,hn⟩
  have hg : ρ p (planeG a b c) = g := by
    simp [planeG,g,Jacobian.equation,x,y,hC]
  have hdx : ρ p (MvPolynomial.pderiv 0 (planeG a b c)) = dx := by
    simp [planeG,dx,Jacobian.dx,x,y,hC,MvPolynomial.pderiv_X,map_ofNat] <;> ring
  have hdy : ρ p (MvPolynomial.pderiv 1 (planeG a b c)) = dy := by
    simp [planeG,dy,Jacobian.dy,x,y,hC,MvPolynomial.pderiv_X,map_ofNat] <;> ring
  let P : Fin 3 → κ p := ![x,y,g]
  let V : Fin 3 → Fin 2 → κ p := ![![1,0],![0,1],![dx,dy]]
  have hP (j : Fin 3) : ρ p (planeFactors a b c j) = P j := by
    fin_cases j
    · rfl
    · rfl
    · exact hg
  have hV (j : Fin 3) (i : Fin 2) : ρ p (MvPolynomial.pderiv i (planeFactors a b c j)) = V j i := by
    fin_cases j <;> fin_cases i
    · change ρ p (MvPolynomial.pderiv 0 (MvPolynomial.X 0)) = 1
      rw [MvPolynomial.pderiv_X_self,map_one]
    · change ρ p (MvPolynomial.pderiv 1 (MvPolynomial.X 0)) = 0
      rw [MvPolynomial.pderiv_X_of_ne (by decide : (0:Fin 2) ≠ 1),map_zero]
    · change ρ p (MvPolynomial.pderiv 0 (MvPolynomial.X 1)) = 0
      rw [MvPolynomial.pderiv_X_of_ne (by decide : (1:Fin 2) ≠ 0),map_zero]
    · change ρ p (MvPolynomial.pderiv 1 (MvPolynomial.X 1)) = 1
      rw [MvPolynomial.pderiv_X_self,map_one]
    · exact hdx
    · exact hdy
  let e : {j : Fin 3 // planeFactors a b c j ∈ p} → {j : Fin 3 // P j = 0} :=
    fun j => ⟨j.val, by rw [← hP]; exact (rho_zero_iff p _).mpr j.property⟩
  have he : Function.Injective e := fun _ _ h =>
    Subtype.ext (congrArg (fun j : {j : Fin 3 // P j = 0} => j.val) h)
  have hi : LinearIndependent (κ p) (fun j : {j : Fin 3 // P j = 0} => V j) :=
    active_three_independent x y g dx dy h
  convert hi.comp e he using 1
  funext j i
  exact hV j i

/-- The local ideal of `X * Y * G` has simple normal crossings at every prime
of the affine plane over a characteristic-zero field. -/
theorem plane_crossing (a b c : K) (ha : a^2 = 1) (hb : b^2 = 1)
    (hc : c ≠ 0) (hd : c^4 ≠ 256) (p : Ideal (MvPolynomial (Fin 2) K)) [p.IsPrime] :
    Crossing (Ideal.span {algebraMap (MvPolynomial (Fin 2) K) (Loc p)
      (MvPolynomial.X 0 * MvPolynomial.X 1 * planeG a b c)}) := by
  have h := crossing_of_active_gradients p (planeFactors a b c)
    (plane_active_gradients a b c ha hb hc hd p)
  rw [Fin.prod_univ_three] at h
  simpa [planeFactors,map_mul] using h

/-- The global boundary ideal in the affine plane is radical, so it represents
the reduced vanishing ideal of its closed zero locus. -/
theorem plane_boundary_radical (a b c : K) (ha : a^2 = 1) (hb : b^2 = 1)
    (hc : c ≠ 0) (hd : c^4 ≠ 256) :
    (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 * planeG a b c}).IsRadical := by
  have hs := squarefree_of_active_gradients (planeFactors a b c)
    (fun q _ => plane_active_gradients a b c ha hb hc hd q)
  rw [Fin.prod_univ_three] at hs
  exact isRadical_iff_span_singleton.mp hs.isRadical

/-- The same crossings statement for the reduced local vanishing ideal. -/
theorem plane_crossing_reduced (a b c : K) (ha : a^2 = 1) (hb : b^2 = 1)
    (hc : c ≠ 0) (hd : c^4 ≠ 256) (p : Ideal (MvPolynomial (Fin 2) K)) [p.IsPrime] :
    Crossing ((Ideal.span {algebraMap (MvPolynomial (Fin 2) K) (Loc p)
      (MvPolynomial.X 0 * MvPolynomial.X 1 * planeG a b c)}).radical) := by
  have hmap := IsLocalization.map_radical p.primeCompl (Loc p)
    (Ideal.span {MvPolynomial.X 0 * MvPolynomial.X 1 * planeG a b c})
  rw [(plane_boundary_radical a b c ha hb hc hd).radical, Ideal.map_span, Set.image_singleton] at hmap
  rw [← hmap]
  exact plane_crossing a b c ha hb hc hd p

/-- Identify the first variable with the outer variable and the second with
the inner variable in the iterated polynomial presentation. -/
def iteratedEquiv (K : Type) [CommRing K] :
    MvPolynomial (Fin 2) K ≃+* Polynomial (Polynomial K) :=
  (MvPolynomial.finSuccEquiv K 1).toRingEquiv.trans
    (Polynomial.mapEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv)

theorem iteratedEquiv_C (a : K) : iteratedEquiv K (MvPolynomial.C a) = Polynomial.C (Polynomial.C a) := by
  change Polynomial.map ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom)
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.C a)) = _
  rw [MvPolynomial.finSuccEquiv_apply, MvPolynomial.eval₂Hom_C, RingHom.comp_apply, Polynomial.map_C]
  congr 1
  simp [MvPolynomial.uniqueAlgEquiv_apply]

theorem iteratedEquiv_X_zero : iteratedEquiv K (MvPolynomial.X 0) = Polynomial.X := by
  change Polynomial.map ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom)
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X 0)) = _
  rw [MvPolynomial.finSuccEquiv_X_zero, Polynomial.map_X]

theorem iteratedEquiv_X_one : iteratedEquiv K (MvPolynomial.X 1) = Polynomial.C Polynomial.X := by
  change Polynomial.map ((MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv.toRingHom)
    (MvPolynomial.finSuccEquiv K 1 (MvPolynomial.X ((0 : Fin 1).succ))) = _
  rw [MvPolynomial.finSuccEquiv_X_succ, Polynomial.map_C]
  congr 1
  simp [MvPolynomial.uniqueAlgEquiv_apply]

/-- `X*Y*G` in the iterated polynomial rings of the arithmetic argument. -/
def iteratedBoundary (a b c : K) : Polynomial (Polynomial K) :=
  (Polynomial.X * Polynomial.C Polynomial.X) *
    ((Polynomial.X ^ 2 - Polynomial.C (Polynomial.C a)) *
      ((Polynomial.C Polynomial.X)^2 - Polynomial.C (Polynomial.C b)) -
      Polynomial.C (Polynomial.C c) * Polynomial.X * Polynomial.C Polynomial.X)

theorem iteratedEquiv_boundary (a b c : K) :
    iteratedEquiv K (MvPolynomial.X 0 * MvPolynomial.X 1 * planeG a b c) =
      iteratedBoundary a b c := by
  simp [planeG,iteratedBoundary,iteratedEquiv_C,iteratedEquiv_X_zero,iteratedEquiv_X_one]

theorem iteratedBoundary_radical (a b c : K) (ha : a^2 = 1) (hb : b^2 = 1)
    (hc : c ≠ 0) (hd : c^4 ≠ 256) : (Ideal.span {iteratedBoundary a b c}).IsRadical := by
  have H := (radical_map_ringEquiv_iff (iteratedEquiv K) _).mpr
    (plane_boundary_radical a b c ha hb hc hd)
  rw [Ideal.map_span, Set.image_singleton] at H
  change (Ideal.span {iteratedEquiv K (MvPolynomial.X 0 * MvPolynomial.X 1 * planeG a b c)}).IsRadical at H
  rwa [iteratedEquiv_boundary] at H

set_option backward.isDefEq.respectTransparency false in
theorem iteratedBoundary_crossing (a b c : K) (ha : a^2 = 1) (hb : b^2 = 1)
    (hc : c ≠ 0) (hd : c^4 ≠ 256) (p : Ideal (Polynomial (Polynomial K))) [p.IsPrime] :
    Crossing (Ideal.span {algebraMap (Polynomial (Polynomial K)) (Localization.AtPrime p)
      (iteratedBoundary a b c)}) := by
  let q := p.comap (iteratedEquiv K).toRingHom
  haveI : q.IsPrime := Ideal.IsPrime.comap (iteratedEquiv K).toRingHom
  have hmap : q.primeCompl.map (iteratedEquiv K).toMonoidHom = p.primeCompl :=
    RingEquiv.map_primeCompl_comap_eq (iteratedEquiv K) p
  let e : Localization.AtPrime q ≃+* Localization.AtPrime p :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime q) (Localization.AtPrime p)
      (iteratedEquiv K) hmap
  have he (f : MvPolynomial (Fin 2) K) :
      e (algebraMap _ (Localization.AtPrime q) f) =
        algebraMap _ (Localization.AtPrime p) (iteratedEquiv K f) :=
    IsLocalization.ringEquivOfRingEquiv_eq (S := Localization.AtPrime q)
      (Q := Localization.AtPrime p) hmap f
  have H := crossing_map_ringEquiv (R := Localization.AtPrime q) (S := Localization.AtPrime p) e
    (plane_crossing a b c ha hb hc hd q)
  rw [Ideal.map_span, Set.image_singleton] at H
  change Crossing (Ideal.span {e (algebraMap _ (Localization.AtPrime q)
    (MvPolynomial.X 0 * MvPolynomial.X 1 * planeG a b c))}) at H
  rwa [he,iteratedEquiv_boundary] at H

end ThreeFactors

end A245046.PlaneCrossing

#print axioms A245046.PlaneCrossing.plane_crossing_reduced
#print axioms A245046.PlaneCrossing.raw_chart_crossing
#print axioms A245046.PlaneCrossing.iteratedBoundary_crossing

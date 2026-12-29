import ExplicitSurface
import Mathlib.RingTheory.DedekindDomain.SInteger
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField Polynomial
open OAI.NumberTheory.Vojta
open A245046.Ambient
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
set_option maxHeartbeats 1600000
noncomputable section
namespace A245046.IntegralModel

variable {X Y S R : Scheme.{0}} {π : X ⟶ S} {p : Y ⟶ R} {f : X ⟶ Y} {r : S ⟶ R}
def squareMap (h : IsPullback f π p r) : pullback π π ⟶ pullback p p :=
  pullback.map π π p p f f r h.w.symm h.w.symm

theorem squarePB (h : IsPullback f π p r) :
    IsPullback (squareMap h) (pullback.fst π π ≫ π) (pullback.fst p p ≫ p) r := by
  have e : IsPullback (squareMap h) (pullback.fst π π) (pullback.fst p p) f := by
    refine IsPullback.of_right ?_ (by rw [squareMap,pullback.map,pullback.lift_fst]) (IsPullback.of_hasPullback p p).flip
    rw [squareMap, pullback.map,pullback.lift_snd, h.w]
    exact ((IsPullback.of_hasPullback π π).paste_vert h.flip).flip
  exact e.paste_vert h

abbrev zeroRing := integers (∅ : Finset (Primes goldenField))
def inc0 := algebraMap RK zeroRing

theorem zero_bijective : Function.Bijective inc0 := by
  have aux (A : Subalgebra RK goldenField) (he : A = ⊥) :
      Function.Bijective (algebraMap RK A) := by
    subst A
    exact (Algebra.botEquivOfInjective (IsFractionRing.injective RK goldenField)).symm.bijective
  apply aux
  simp only [zeroRing, integers, Finset.coe_empty, IsDedekindDomain.integer_empty]

instance zero_iso : IsIso (spMap inc0) := by
  have : IsIso (CommRingCat.ofHom inc0) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr zero_bijective
  unfold spMap
  infer_instance

def counting {π : X ⟶ sp goldenField} (p : Y ⟶ sp RK) [IsProper p] (f : X ⟶ Y)
    (h : IsPullback f π p (spMap incK)) : CountingModel π where
  S₀ := ∅
  Y := Y
  model := p ≫ inv (spMap inc0)
  proper := by infer_instance
  j := f
  genericFibre := by
    have e : spMap incK ≫ inv (spMap inc0) = spMap zeroRing.val.toRingHom := by
      rw [← Category.comp_id (spMap zeroRing.val.toRingHom),← IsIso.hom_inv_id (spMap inc0),
        ← Category.assoc,← Spec.map_comp]
      rfl
    have h' : IsPullback (spMap incK) (𝟙 (sp goldenField)) (inv (spMap inc0))
        (spMap zeroRing.val.toRingHom) := IsPullback.of_vert_isIso ⟨by rw [Category.id_comp,e]⟩
    simpa using h.paste_vert h'

structure Base where
  Y : Scheme.{0}
  p : Y ⟶ sp RK
  [proper : IsProper p]
  f : line goldenField ⟶ Y
  pb : IsPullback f (projection goldenField) p (spMap incK)
  j : sp RK[X] ⟶ Y
  [imm : IsOpenImmersion j]
  over : j ≫ p = spMap (algebraMap RK RK[X])
  eval : ∀ z : RK, spMap (incK.comp (evalRingHom z)) ≫ j =
    (linePoint goldenField (incK z)).val ≫ f
attribute [instance] Base.proper Base.imm
variable (d : Base)
def Base.lineModel : CountingModel (projection goldenField) :=
  counting d.p d.f d.pb

instance properProduct : IsProper (pullback.fst d.p d.p ≫ d.p) := by
  have : IsProper (pullback.fst d.p d.p) := inferInstance
  infer_instance

def Base.productModel : CountingModel (structureMap goldenField) :=
  counting (pullback.fst d.p d.p ≫ d.p) (squareMap d.pb) (squarePB d.pb)

abbrev pr := spMap (algebraMap RK RK[X])
abbrev xx := spMap (mapRingHom (algebraMap RK RK[X]))
abbrev yy := spMap (C : RK[X] →+* (RK[X])[X])

theorem squareRing (A B : Type) [CommRing A] [CommRing B] [Algebra A B] :
    IsPullback (spMap (algebraMap B B[X])) (spMap (mapRingHom (algebraMap A B)))
      (spMap (algebraMap A B)) (spMap (algebraMap A A[X])) := by
  let := Polynomial.algebra A B
  exact isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isPushout A B A[X] B[X])

theorem cart : IsPullback xx yy pr pr := (squareRing RK RK[X]).flip

def Base.chart : sp R₂ ⟶ pullback d.p d.p :=
  cart.isoPullback.hom ≫ pullback.map pr pr d.p d.p d.j d.j (𝟙 (sp RK))
    (by rw [Category.comp_id,d.over]) (by rw [Category.comp_id,d.over])
instance chartOpen : IsOpenImmersion d.chart := by
  unfold Base.chart
  infer_instance
theorem chartFst : d.chart ≫ pullback.fst _ _ = xx ≫ d.j := by
  rw [Base.chart,Category.assoc,pullback.map,pullback.lift_fst,← Category.assoc,
    IsPullback.isoPullback_hom_fst]
theorem chartSnd : d.chart ≫ pullback.snd _ _ = yy ≫ d.j := by
  rw [Base.chart,Category.assoc,pullback.map,pullback.lift_snd,← Category.assoc,
    IsPullback.isoPullback_hom_snd]

theorem compX (x y : RK) :
    spMap (incK.comp (ev x y)) ≫ xx = spMap (incK.comp (evalRingHom x)) := by
  have he : (ev x y).comp (mapRingHom (algebraMap RK RK[X])) = evalRingHom x := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [ev, algebraMap_eq]
    · simp [ev]
  rw [← Spec.map_comp]
  exact congrArg (fun f : RK[X] →+* RK => spMap (incK.comp f)) he

theorem compY (x y : RK) :
    spMap (incK.comp (ev x y)) ≫ yy = spMap (incK.comp (evalRingHom y)) := by
  have he : (ev x y).comp (C : RK[X] →+* R₂) = evalRingHom y :=
    RingHom.ext fun p => by simp [ev]
  rw [← Spec.map_comp]
  exact congrArg (fun f : RK[X] →+* RK => spMap (incK.comp f)) he

theorem evalChart (x y : RK) :
    spMap (incK.comp (ev x y)) ≫ d.chart =
      (surfacePoint goldenField (incK x) (incK y)).val ≫ squareMap d.pb := by
  change _ = pairPoint _ _ _ ≫ _
  apply pullback.hom_ext
  · rw [Category.assoc,chartFst,← Category.assoc,compX,d.eval,Category.assoc,
      squareMap,pullback.map,pullback.lift_fst,pairPoint,pullback.lift_fst_assoc]
    rfl
  · rw [Category.assoc,chartSnd,← Category.assoc,compY,d.eval,Category.assoc,
      squareMap,pullback.map,pullback.lift_snd,pairPoint,pullback.lift_snd_assoc]
    rfl

end A245046.IntegralModel
#print axioms A245046.IntegralModel.Base.productModel
#print axioms A245046.IntegralModel.evalChart

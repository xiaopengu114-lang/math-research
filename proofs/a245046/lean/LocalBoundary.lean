import EquationClass
open AlgebraicGeometry CategoryTheory Scheme.IdealSheafData
open OAI.NumberTheory.Vojta
open OAI.NumberTheory.Transcendence
noncomputable section
namespace A245046
variable {Y : Scheme.{0}} {L : Y.Line} {s : Y.Raw} {Z : Set Y}

def OnBoundary (Z : Set Y) (s : Y.Raw) : Prop :=
  ∀ x, x ∈ Z ↔ ¬ IsUnit (s x)

def ReducedSection (s : Y.Raw) : Prop :=
  ∀ x, (Ideal.span {s x}).IsRadical

def TransverseSection (s : Y.Raw) : Prop :=
  ∀ x, Crossing (Ideal.span {s x})

theorem section_vanishing (hr : L.Reg s) (he : OnBoundary Z s) (hd : ReducedSection s)
    (x : Y) : (vanishing Z).stalk x = Ideal.span {s x} := by
  obtain ⟨I,hI⟩ := exists_ideal_line hr
  have eq : TopologicalSpace.Closeds.closure Z = I.support := by
    have hh : Z = (I.support : Set Y) := by
      ext y
      change y ∈ Z ↔ y ∈ I.support
      rw [he y,mem_support_iff_stalk_ne_top,hI,ne_eq,Ideal.span_singleton_eq_top]
    rw [hh]
    exact SetLike.coe_injective I.support.isClosed.closure_eq
  unfold vanishing
  rw [eq,vanishingIdeal_support,stalk_radical,hI,(hd x).radical]

theorem section_cuts (hr : L.Reg s) (he : OnBoundary Z s) (hd : ReducedSection s) :
    Geometry.Cuts (Geometry.boundaryIdeal (vanishing Z).support) L s := by
  refine ⟨hr, fun x => ?_⟩
  have eq : (vanishing Z).support = TopologicalSpace.Closeds.closure Z :=
    SetLike.coe_injective (coe_support_vanishingIdeal _)
  rw [eq]
  change (vanishing (closure Z)).stalk x = _
  have hh : vanishing (closure Z) = vanishing Z := by
    unfold vanishing
    congr 1
    exact SetLike.coe_injective (closure_closure (s := Z))
  rw [hh]
  exact section_vanishing hr he hd x

theorem section_snc (hr : L.Reg s) (he : OnBoundary Z s) (hd : ReducedSection s)
    (ht : TransverseSection s) : HasSimpleNormalCrossings (vanishing Z) := by
  intro x
  change Crossing ((vanishing Z).stalk x)
  rw [section_vanishing hr he hd x]
  exact ht x
end A245046
#print axioms A245046.section_cuts
#print axioms A245046.section_snc


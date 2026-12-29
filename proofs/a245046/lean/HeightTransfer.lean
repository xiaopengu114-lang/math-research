import OAI.NumberTheory.Vojta.Statements
import Mathlib.Tactic.Linarith

/-!
Arithmetic consequence of the exact type of OpenAI/math's bounded-degree theorem.
The theorem is a parameter here so the specialization can be checked independently.
The implementation in OAI.NumberTheory.Vojta.Main is linked in a separate module.
-/

open CategoryTheory AlgebraicGeometry OAI.NumberTheory.Vojta
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num

namespace A245046

def Truncated : Prop :=
  ∀ {K : Type} [Field K] [NumberField K]
    (X : Scheme.{0}) (π : X ⟶ sp K) [Smooth π] [IsProper π] [IsIntegral X]
    (D : X.IdealSheafData) (_ : HasNormalCrossings D)
    (A : X.Modules) (_ : IsLine A) (_ : Big π A)
    (M : CountingModel π) (r : ℕ) (_ : 1 ≤ r) (ε : ℝ) (_ : 0 < ε),
    ∃ Z : Set X, IsClosed Z ∧ Z ≠ Set.univ ∧ (D.support : Set X) ⊆ Z ∧
      ∀ (h_KD h_A : AlgPt π → ℝ), Weil (logCanonicalBundle π D) h_KD → Weil A h_A →
        ∃ C : ℝ, ∀ x : AlgPt π, ∀ P : FieldOfDefinition x,
          supp x.val ∉ Z → Module.finrank K P.F ≤ r →
          h_KD x ≤ normalizedLogDiscriminant P.F + count M D.support P.desc + ε * h_A x + C

/-- The data for one application, before the exceptional locus is chosen. -/
structure HeightData where
  K : Type
  [fieldK : Field K]
  [numberK : NumberField K]
  X : Scheme.{0}
  π : X ⟶ sp K
  [smooth : Smooth π]
  [proper : IsProper π]
  [integral : IsIntegral X]
  D : X.IdealSheafData
  crossings : HasNormalCrossings D
  A : X.Modules
  line : IsLine A
  big : Big π A
  model : CountingModel π
  adj : AlgPt π → ℝ
  ample : AlgPt π → ℝ
  adjWeil : Weil (logCanonicalBundle π D) adj
  ampleWeil : Weil A ample

attribute [local instance] HeightData.fieldK HeightData.numberK HeightData.smooth
  HeightData.proper HeightData.integral

namespace HeightData
variable (d : HeightData)

def Exceptional (Z : Set d.X) : Prop :=
  IsClosed Z ∧ Z ≠ Set.univ ∧ (d.D.support : Set d.X) ⊆ Z

/-- Separately record the four comparisons needed from the explicit model.
H is the reference height, w is the log-canonical weight, B bounds counting,
and L is a common additive error independent of the point. -/
def Fits (Z : Set d.X) (H w B L : ℝ) : Prop :=
  ∃ x : AlgPt d.π, ∃ P : FieldOfDefinition x,
    supp x.val ∉ Z ∧ Module.finrank d.K P.F ≤ 1 ∧
    normalizedLogDiscriminant P.F ≤ L ∧
    count d.model d.D.support P.desc ≤ B + L ∧
    w * H - L ≤ d.adj x ∧ d.ample x ≤ H + L

theorem transfer (v : Truncated) (ε : ℝ) (he : 0 < ε) :
    ∃ Z : Set d.X, d.Exceptional Z ∧ ∃ C : ℝ, ∀ H w B L : ℝ,
      d.Fits Z H w B L → (w - ε)*H ≤ B + (3+ε)*L + C := by
  obtain ⟨Z,hz,hp,hd,h⟩ := v d.X d.π d.D d.crossings d.A d.line d.big
    d.model 1 le_rfl ε he
  obtain ⟨C,hC⟩ := h d.adj d.ample d.adjWeil d.ampleWeil
  refine ⟨Z,⟨hz,hp,hd⟩,C,?_⟩
  rintro H w B L ⟨x,P,hx,hr,disc,ct,adj,amp⟩
  linarith only [hC x P hx hr, disc, ct, adj, mul_le_mul_of_nonneg_left amp he.le]

end HeightData
end A245046
#print axioms A245046.HeightData.transfer


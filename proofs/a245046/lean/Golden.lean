import Concrete
import DoubleCount
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

open Polynomial NumberField IntermediateField
open OAI.NumberTheory.Vojta
attribute [local instance] FieldOfDefinition.num A245046.HeightData.fieldK
  A245046.HeightData.numberK

noncomputable section
namespace A245046

def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_sq : phi^2 = phi + 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  unfold phi
  nlinarith

theorem phi_gt_one : 1 < phi := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  unfold phi
  nlinarith [Real.sqrt_nonneg 5]

def goldenField : IntermediateField ℚ ℝ := IntermediateField.adjoin ℚ {phi}

instance goldenNumberField : NumberField goldenField where
  to_charZero := inferInstance
  to_finiteDimensional := by
    have h : IsIntegral ℚ phi := by
      refine ⟨X^2 - (X + 1), monic_X_pow_sub ?_, ?_⟩
      · have hd : (X + 1 : ℚ[X]).degree = 1 := by simpa only [map_one] using degree_X_add_C (1 : ℚ)
        rw [hd]; decide
      · simp [phi_sq]
    exact IntermediateField.adjoin.finiteDimensional h

def alpha : goldenField := ⟨phi, IntermediateField.mem_adjoin_simple_self ℚ phi⟩
def emb : goldenField →+* ℝ := goldenField.val.toRingHom

theorem emb_alpha : emb alpha = phi := rfl

theorem alpha_sq : alpha^2 = alpha+1 := by
  apply emb.injective
  simp only [map_pow, map_add, map_one, emb_alpha, phi_sq]

theorem alpha_ne : alpha ≠ 0 := by
  intro h
  have e := alpha_sq
  rw [h] at e
  norm_num at e

def alphaInt : 𝓞 goldenField := ⟨alpha, golden_isIntegral alpha alpha_sq⟩

theorem alphaInt_sq : alphaInt^2 = alphaInt + 1 := by
  apply Subtype.ext
  exact alpha_sq

theorem alpha_unit : IsUnit alphaInt := by
  refine isUnit_iff_exists_inv.mpr ⟨alphaInt - 1, ?_⟩
  rw [mul_sub, ← pow_two, alphaInt_sq, mul_one, add_sub_cancel_left]

theorem binet_integral (i j k B : ℕ)
    (h : ((phi^i)^2 - (-1 : ℝ)^i) * ((phi^j)^2 - (-1 : ℝ)^j) - 5*(B : ℝ)*phi^i*phi^j =
      5*phi^i*phi^j*(k : ℝ)^2) :
    ((alphaInt^i)^2 - (-1)^i) * ((alphaInt^j)^2 - (-1)^j)
        - 5*(B : 𝓞 goldenField)*alphaInt^i*alphaInt^j =
      5*alphaInt^i*alphaInt^j*(k : 𝓞 goldenField)^2 := by
  let σ := emb.comp (algebraMap (𝓞 goldenField) goldenField)
  have hs : σ alphaInt = phi := rfl
  have hi : Function.Injective σ := emb.injective.comp (IsFractionRing.injective (𝓞 goldenField) goldenField)
  apply hi
  simpa only [map_sub, map_mul, map_pow, map_natCast, map_neg, map_one, map_ofNat, hs] using h

end A245046
#print axioms A245046.alpha_unit
#print axioms A245046.binet_integral

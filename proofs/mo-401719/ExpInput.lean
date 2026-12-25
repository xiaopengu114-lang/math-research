import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.FieldTheory.AlgebraicClosure

/-
The three definitions below are the bare interface used in OpenAI's
openai/math project at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Adapted from Basic.lean, Shared/Logs.lean and Exponential/Numerical/OverLog.lean.
They introduce no proof of ExpOverLog. See LICENSE.txt (Apache 2.0).
-/
noncomputable section
namespace OAI.NumberTheory.Transcendence
abbrev qbar : IntermediateField ℚ ℂ := algebraicClosure ℚ ℂ

def logField : IntermediateField qbar ℂ :=
  IntermediateField.adjoin qbar {z | Complex.exp z ∈ qbar}

namespace Exponential
def ExpOverLog : Prop :=
  ∀ β : qbar, β ≠ 0 → Transcendental logField (Complex.exp β)

end Exponential
end OAI.NumberTheory.Transcendence
end

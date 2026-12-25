import MO311485

/-!
# From complex Schanuel to reciprocal quadratic sums

The input below is the exact public type of the OpenAI theorem.
The application to that proof is in the final module.
-/

noncomputable section
namespace MO311485

open Complex Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

def SchanuelStatement : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℂ), LinearIndependent ℚ u →
    (n : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ
      (Set.range u ∪ Set.range (Complex.exp ∘ u)))

abbrev PiField := IntermediateField.adjoin ℚ ({(Real.pi : ℂ)} : Set ℂ)

abbrev PiClosure := algebraicClosure PiField ℂ

theorem trdeg_simple_le_one (p : ℂ) :
    Algebra.trdeg ℚ (IntermediateField.adjoin ℚ ({p} : Set ℂ)) ≤ 1 := by
  rw [← trdeg_add_eq ℚ (Algebra.adjoin ℚ ({p} : Set ℂ)),
    trdeg_eq_zero (R := Algebra.adjoin ℚ ({p} : Set ℂ)), add_zero]
  suffices ∀ A : Subalgebra ℚ ℂ, A = (Polynomial.aeval (R := ℚ) p).range →
      Algebra.trdeg ℚ A ≤ 1 from this _ (Algebra.adjoin_singleton_eq_range_aeval ℚ p)
  rintro _ rfl
  have h := trdeg_le_of_surjective (Polynomial.aeval (R := ℚ) p).rangeRestrict
    (AlgHom.rangeRestrict_surjective _)
  simpa only [Polynomial.trdeg_of_isDomain] using h

theorem trdeg_piClosure : Algebra.trdeg ℚ PiClosure ≤ 1 := by
  rw [← trdeg_add_eq ℚ PiField, trdeg_eq_zero (R := PiField) (A := PiClosure), add_zero]
  exact trdeg_simple_le_one _

theorem pi_mem : (Real.pi : ℂ) ∈ PiClosure := by
  exact PiClosure.algebraMap_mem ⟨_, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩

theorem alg_mem {x : ℂ} (hx : IsAlgebraic ℚ x) : x ∈ PiClosure :=
  mem_algebraicClosure_iff.mpr (hx.tower_top PiField)

theorem i_mem : I ∈ PiClosure := by
  apply alg_mem
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [Complex.I_sq]
  exact (isAlgebraic_one).neg

theorem exp_not_alg_pi (sch : SchanuelStatement) {z : ℂ} (ha : IsAlgebraic ℚ z)
    (hq : ¬ RationalValue z) :
    Transcendental PiField (Complex.exp (2 * Real.pi * I * z)) := by
  let a : ℂ := 2 * Real.pi * I
  let u : Fin 2 → ℂ := ![a*z, a]
  have ha0 : a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hu : LinearIndependent ℚ u := by
    rw [linearIndependent_fin2]
    refine ⟨ha0, fun r hr => hq ⟨r, ?_⟩⟩
    change r • a = a * z at hr
    rw [Rat.smul_def, mul_comm] at hr
    exact mul_left_cancel₀ ha0 hr
  intro h
  have hm : a ∈ PiClosure := PiClosure.mul_mem
    (PiClosure.mul_mem (by norm_num) pi_mem) i_mem
  have he : Complex.exp (a*z) ∈ PiClosure := mem_algebraicClosure_iff.mpr h
  have hle : IntermediateField.adjoin ℚ
      (Set.range u ∪ Set.range (Complex.exp ∘ u)) ≤ PiClosure.restrictScalars ℚ := by
    apply IntermediateField.adjoin_le_iff.mpr
    rintro x (⟨i,rfl⟩ | ⟨i,rfl⟩)
    · fin_cases i
      · exact PiClosure.mul_mem hm (alg_mem ha)
      · exact hm
    · fin_cases i
      · exact he
      · change Complex.exp (2*Real.pi*I) ∈ PiClosure
        rw [exp_two_pi_mul_I]
        exact PiClosure.one_mem
  have hl := trdeg_le_of_injective (IntermediateField.inclusion hle)
    (IntermediateField.inclusion hle).injective
  have h2 : ((2 : ℕ) : Cardinal) ≤ 1 := (sch 2 u hu).trans (hl.trans trdeg_piClosure)
  norm_num at h2

theorem nonsquare_root_alg {z : ℂ} {d : ℤ} (hz : z^2 = (d : ℂ)) :
    IsAlgebraic ℚ z := by
  apply IsAlgebraic.of_pow (show 0 < 2 by decide)
  rw [hz]
  exact isAlgebraic_intCast _

theorem nonsquare_root_irr {z : ℂ} {d : ℤ} (hd : ¬ IsSquare d) (hz : z^2 = (d : ℂ)) :
    ¬ RationalValue z := by
  rintro ⟨r,rfl⟩
  apply hd
  apply Rat.isSquare_intCast_iff.mp
  refine ⟨r, ?_⟩
  rw [sq] at hz
  exact_mod_cast hz.symm

theorem quad_over_pi (sch : SchanuelStatement) {d : ℤ} (hd : ¬ IsSquare d) :
    Transcendental PiField (S (quad d) : ℂ) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (d : ℂ) (show 0 < 2 by decide)
  have ha := nonsquare_root_alg hz
  have he := exp_not_alg_pi sch ha (nonsquare_root_irr hd hz)
  intro h
  exact outside_field PiClosure.toSubfield hd hz pi_mem i_mem (alg_mem ha)
    (fun h' => he (mem_algebraicClosure_iff.mp h')) (mem_algebraicClosure_iff.mpr h)

theorem real_transcendental {s : ℝ} (h : Transcendental PiField (s : ℂ)) :
    Transcendental ℚ s := by
  intro hs
  apply h
  exact (hs.algHom (IsScalarTower.toAlgHom ℚ ℝ ℂ)).tower_top PiField

theorem quad_real (sch : SchanuelStatement) {d : ℤ} (hd : ¬ IsSquare d) :
    Transcendental ℚ (S (quad d)) :=
  real_transcendental (quad_over_pi sch hd)

end MO311485


import JointWindows
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod

/-!
Simultaneous hits in arbitrarily long blocks of consecutive dyadic bins.
All indices are positive integers, all hits are strict, and we count
distinct real values for each sequence in every bin.
-/
noncomputable section
namespace MO420694
open Real Set

theorem finite_windows {ι : Type} [Fintype ι] (v : ι → Bool) (a b : ι → ℝ)
    (ok : ∀ i, 0 < a i ∧ a i < b i ∧ b i < 1) :
    ∃ d : ι → ℕ, ∀ B : ℕ, ∃ k : ℕ, B < k ∧
      ∀ i, d i < k ∧ a i < ww (v i) (d i) k ∧ ww (v i) (d i) k < b i := by
  let e := Fintype.equivFin ι
  obtain ⟨d,hd⟩ := joint_windows (fun j => v (e.symm j)) (fun j => a (e.symm j))
    (fun j => b (e.symm j)) (fun j => ok (e.symm j))
  refine ⟨fun i => d (e i),?_⟩
  intro B
  obtain ⟨k,hk,hh⟩ := hd B
  exact ⟨k,hk,fun i => by simpa only [Equiv.symm_apply_apply] using hh (e i)⟩

def countOpen (f : ℝ → ℝ) (k : ℕ) : ENat :=
  (((fun n : ℕ => f (n:ℝ) ^ 2 / (2:ℝ)^n) '' Ioi 0) ∩
     Ioo (1 / (2:ℝ)^(k+1)) (1 / (2:ℝ)^k)).encard

/-- A single run of L bins, all with at least r distinct values
from each of sine and cosine, can occur beyond any bound B. -/
theorem joint_blocks (r L B : ℕ) :
    ∃ k : ℕ, B < k ∧ ∀ j : ℕ, j < L →
      (r:ENat) ≤ countOpen Real.sin (k+j) ∧ (r:ENat) ≤ countOpen Real.cos (k+j) := by
  let D : ℝ := 2*r + 2
  have dp : 0 < D := by unfold D; positivity
  let a (i : Fin r) := ((r:ℝ) + 1 + i.val) / D
  let b (i : Fin r) := ((r:ℝ) + 2 + i.val) / D
  have low (i : Fin r) : 1/2 ≤ a i := by
    unfold a
    rw [le_div_iff₀ dp]
    unfold D
    linarith [Nat.cast_nonneg (α := ℝ) i.val]
  have ok (i : Fin r) : 0 < a i ∧ a i < b i ∧ b i < 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (low i), ?_, ?_⟩
    · exact div_lt_div_of_pos_right (by linarith : (r:ℝ) + 1 + i.val < r + 2 + i.val) dp
    · have hi : (i.val:ℝ) < r := by exact_mod_cast i.isLt
      rw [show b i = ((r:ℝ)+2+i.val)/D from rfl,div_lt_one dp]
      unfold D
      linarith
  let left (u : Bool × Fin L × Fin r) := a u.2.2 / (2:ℝ)^u.2.1.val
  let right (u : Bool × Fin L × Fin r) := b u.2.2 / (2:ℝ)^u.2.1.val
  have fine (u : Bool × Fin L × Fin r) : 0 < left u ∧ left u < right u ∧ right u < 1 := by
    obtain ⟨h1,h2,h3⟩ := ok u.2.2
    have pos : 0 < (2:ℝ)^u.2.1.val := by positivity
    exact ⟨div_pos h1 pos,div_lt_div_of_pos_right h2 pos,
      (div_lt_one pos).mpr (h3.trans_le (one_le_pow₀ (by norm_num)))⟩
  obtain ⟨d,hd⟩ := finite_windows Prod.fst left right fine
  obtain ⟨k,hB,hk⟩ := hd B
  refine ⟨k,hB,?_⟩
  intro j hj
  let l : Fin L := ⟨j,hj⟩
  have each (t : Bool) : (r:ENat) ≤ countOpen (wave t) (k+j) := by
    let c (i : Fin r) := d (t,l,i)
    have hit (i : Fin r) : c i < k ∧ a i / 2^j < ww t (c i) k ∧
        ww t (c i) k < b i / 2^j := hk (t,l,i)
    let f (i : Fin r) := ww t (c i) k / 2^k
    have kp : 0 < (2:ℝ)^k := by positivity
    have jp : 0 < (2:ℝ)^j := by positivity
    have hm : StrictMono f := by
      intro i m him
      have h : i.val + 1 ≤ m.val := him
      have h' : (i.val:ℝ) + 1 ≤ m.val := by exact_mod_cast h
      have sep : b i / 2^j ≤ a m / 2^j := by
        apply div_le_div_of_nonneg_right _ jp.le
        unfold a b
        exact div_le_div_of_nonneg_right (by linarith) dp.le
      exact div_lt_div_of_pos_right
        (((hit i).2.2.trans_le sep).trans (hit m).2.1) kp
    have map : MapsTo f univ
        (((fun n : ℕ => wave t (n:ℝ) ^ 2 / (2:ℝ)^n) '' Ioi 0) ∩
          Ioo (1 / (2:ℝ)^(k+j+1)) (1 / (2:ℝ)^(k+j))) := by
      intro i _
      obtain ⟨hi,hl,hu⟩ := hit i
      constructor
      · refine ⟨k - c i, Nat.sub_pos_of_lt hi, ?_⟩
        dsimp only [f, ww]
        rw [Nat.cast_sub hi.le, pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) hi.le]
        field_simp
      · constructor
        · rw [show 1 / (2:ℝ)^(k+j+1) = ((1 / 2) / 2^j) / 2^k by
                rw [pow_succ,pow_add]
                field_simp]
          exact div_lt_div_of_pos_right
            ((div_le_div_of_nonneg_right (low i) jp.le).trans_lt hl) kp
        · rw [show 1 / (2:ℝ)^(k+j) = (1 / 2^j) / 2^k by
                rw [pow_add]
                field_simp]
          exact div_lt_div_of_pos_right
            (hu.trans (div_lt_div_of_pos_right (ok i).2.2 jp)) kp
    simpa [countOpen] using encard_le_encard_of_injOn map hm.injective.injOn
  exact ⟨each false,each true⟩

theorem joint_blocks_integer (r L B : ℕ) :
    ∃ k : ℤ, (B:ℤ) < k ∧ ∀ j : ℕ, j < L →
       (r:ENat) ≤ countZ Real.sin (k+j) ∧ (r:ENat) ≤ countZ Real.cos (k+j) := by
  obtain ⟨k,hk,hh⟩ := joint_blocks r L B
  have inc (f : ℝ → ℝ) (p : ℕ) : countOpen f p ≤ countZ f p := by
    unfold countOpen countZ
    apply encard_mono
    rintro y ⟨⟨n,_,rfl⟩,lo,hi⟩
    refine ⟨⟨(n:ℤ),by simp⟩,?_⟩
    rw [← Nat.cast_succ, zpow_natCast, zpow_natCast]
    exact ⟨lo.le,hi.le⟩
  refine ⟨k,by exact_mod_cast hk,?_⟩
  intro j hj
  rw [← Nat.cast_add]
  exact ⟨(hh j hj).1.trans (inc _ _),(hh j hj).2.trans (inc _ _)⟩

end MO420694
end

#print axioms MO420694.joint_blocks
#print axioms MO420694.joint_blocks_integer

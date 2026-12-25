import Twist

/-!
# Regularity at a specialization

A value x is regular if it can be written with a denominator that specializes
to a nonzero number. A denominator that vanishes and has a nonvanishing
numerator gives the opposite certificate. This uses only finite identities.
-/
noncomputable section

namespace MO311485
variable {δ : Derivation ℚ ℂ ℂ} {t x y : ℂ}

def RegularAt (δ : Derivation ℚ ℂ ℂ) (t x : ℂ) : Prop :=
  ∃ a b u : ℂ, Twist δ t a b ∧ b ≠ 0 ∧ Twist δ t (a*x) u

namespace RegularAt

theorem fixed (h : δ x = 0) : RegularAt δ t x :=
  ⟨1,1,x,Twist.fixed δ.map_one_eq_zero,one_ne_zero,by rw [one_mul]; exact Twist.fixed h⟩

theorem add (h : RegularAt δ t x) (g : RegularAt δ t y) : RegularAt δ t (x+y) := by
  obtain ⟨a,b,u,ha,hb,hu⟩ := h
  obtain ⟨c,d,v,hc,hd,hv⟩ := g
  refine ⟨a*c,b*d,u*d+b*v,ha.mul hc,mul_ne_zero hb hd,?_⟩
  rw [show a*c*(x+y) = a*x*c + a*(c*y) by ring]
  exact (hu.mul hc).add (ha.mul hv)

theorem sub (h : RegularAt δ t x) (g : RegularAt δ t y) : RegularAt δ t (x-y) := by
  obtain ⟨a,b,u,ha,hb,hu⟩ := h
  obtain ⟨c,d,v,hc,hd,hv⟩ := g
  refine ⟨a*c,b*d,u*d-b*v,ha.mul hc,mul_ne_zero hb hd,?_⟩
  rw [show a*c*(x-y) = a*x*c - a*(c*y) by ring]
  exact (hu.mul hc).sub (ha.mul hv)

theorem sum {ι : Type} (s : Finset ι) {g : ι → ℂ}
    (h : ∀ i ∈ s, RegularAt δ t (g i)) : RegularAt δ t (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (fixed (δ := δ) (t := t) (map_zero δ))
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem no_pole (h : RegularAt δ t x) {a b : ℂ}
    (ha : Twist δ t a 0) (hb : Twist δ t (a*x) b) : b = 0 := by
  obtain ⟨c,d,v,hc,hd,hv⟩ := h
  have he := ha.mul hv
  rw [zero_mul,show a*(c*x) = c*(a*x) by ring] at he
  exact (mul_eq_zero.mp ((hc.mul hb).unique he)).resolve_left hd

theorem pole_sum {ι : Type} (s : Finset ι) {g : ι → ℂ}
    {a b : ℂ} (ha : Twist δ t a 0) (hb : Twist δ t (a*x) b) (hbn : b ≠ 0)
    (hx : ∃ i ∈ s, g i = x) (hall : ∀ i ∈ s, g i = x ∨ RegularAt δ t (g i)) :
    ¬ RegularAt δ t (∑ i ∈ s, g i) := by
  classical
  intro h
  let u := s.filter (fun i => g i = x)
  let v := s.filter (fun i => ¬g i = x)
  have hv : RegularAt δ t (∑ i ∈ v, g i) := by
    apply sum
    intro i hi
    obtain ⟨hs,hn⟩ := Finset.mem_filter.mp hi
    exact (hall i hs).resolve_left hn
  have hm : (∑ i ∈ u, g i) + (∑ i ∈ v, g i) = ∑ i ∈ s, g i :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  rw [← hm] at h
  have hu := h.sub hv
  rw [add_sub_cancel_right] at hu
  have he : (∑ i ∈ u, g i) = (u.card : ℂ) * x := by
    calc
      _ = ∑ _i ∈ u, x := Finset.sum_congr rfl fun _ hi => (Finset.mem_filter.mp hi).2
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  rw [he] at hu
  have hne : u.card ≠ 0 := by
    obtain ⟨i,hi,he⟩ := hx
    exact (Finset.card_pos.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,he⟩⟩).ne'
  have hr : Twist δ t (u.card : ℂ) u.card := Twist.fixed (δ.map_natCast _)
  have hz := hr.mul hb
  rw [mul_left_comm] at hz
  exact (mul_ne_zero (Nat.cast_ne_zero.mpr hne) hbn) (hu.no_pole ha hz)

end RegularAt
end MO311485


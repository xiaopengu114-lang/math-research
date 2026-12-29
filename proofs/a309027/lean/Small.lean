import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/- Adapted from Cameron-Lyons, Left to Solve reduction
   oeis-a309027.R1.H2.R1, commit d55406a94363a74a2c5d21a41fd2925f7405db4d.
   The following descent is independent of the statement module. -/
namespace A309027
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
section NormDescent

private abbrev Quad := Zsqrtd (-2)

/-- Round both coordinates of x·conj(y)/N(y) to the nearest integers. -/
private def quotient (x y : Quad) : Quad :=
  let u := x * star y
  let n := y.norm.natAbs
  ⟨u.re.bdiv n, u.im.bdiv n⟩

private lemma remainder_lt (x y : Quad) (hy : y ≠ 0) :
    (x-y*quotient x y).norm.natAbs < y.norm.natAbs := by
  let n := y.norm.natAbs
  have hny : (n : ℤ) = y.norm := Int.natAbs_of_nonneg (Zsqrtd.norm_nonneg (by decide) y)
  have hpos : 0 < n := by
    have := (Zsqrtd.norm_eq_zero_iff (by decide : (-2:ℤ)<0) y).not.mpr hy
    omega
  let u := x * star y
  let v : Quad := ⟨u.re.bmod n, u.im.bmod n⟩
  have hrem : (x-y*quotient x y) * star y = v := by
    calc
      _ = u - (y*star y)*quotient x y := by dsimp [u]; ring
      _ = v := by
        rw [← Zsqrtd.norm_eq_mul_conj, ← hny]
        ext <;> simp [v, quotient, u, n, Int.bmod_eq_self_sub_mul_bdiv]
  have hb (a : ℤ) : 4*(a.bmod n)^2 ≤ (n : ℤ)^2 := by
    have h1 := Int.le_bmod (x := a) hpos
    have h2 := Int.bmod_lt (x := a) hpos
    have hl : 0 ≤ (n:ℤ) + 2*a.bmod n := by omega
    have hr : 0 ≤ (n:ℤ) - 2*a.bmod n := by omega
    nlinarith [mul_nonneg hl hr]
  have hbound : v.norm < (n:ℤ)^2 := by
    dsimp [v, Zsqrtd.norm]
    have hn : (0:ℤ)<n := by exact_mod_cast hpos
    nlinarith [hb u.re, hb u.im, sq_pos_of_pos hn]
  rw [← hrem, Zsqrtd.norm_mul, Zsqrtd.norm_conj, ← hny, sq] at hbound
  have h := lt_of_mul_lt_mul_right (by exact hbound) (by positivity : 0 ≤ (n:ℤ))
  have hn0 := Zsqrtd.norm_nonneg (by decide : (-2:ℤ)≤0) (x-y*quotient x y)
  omega

private noncomputable local instance : EuclideanDomain Quad :=
  { Zsqrtd.commRing, (inferInstance : Nontrivial Quad) with
    quotient := quotient
    remainder := fun x y => x-y*quotient x y
    quotient_zero := by intro a; ext <;> simp [quotient, Int.bdiv]
    quotient_mul_add_remainder_eq := fun a b => by ring
    r := fun a b => a.norm.natAbs < b.norm.natAbs
    r_wellFounded := (measure (fun x : Quad => x.norm.natAbs)).wf
    remainder_lt := fun a b h => remainder_lt a b h
    mul_left_not_lt := fun a b hb => by
      change ¬ (a*b).norm.natAbs < a.norm.natAbs
      rw [Zsqrtd.norm_mul, Int.natAbs_mul]
      have hnorm := (Zsqrtd.norm_eq_zero_iff (by decide : (-2:ℤ)<0) b).not.mpr hb
      have hn : 1 ≤ b.norm.natAbs := by omega
      exact not_lt.mpr (Nat.le_mul_of_pos_right _ hn) }

/-- A Bézout relation between the coordinates gives 4 in the ideal generated
by w and its conjugate. Their odd norm then gives 1 in the same ideal. -/
private lemma conjugate_coprime (w : Quad) (p k : ℕ) (hp : p % 8 = 3)
    (hprim : IsCoprime w.re w.im) (hn : w.norm = (p:ℤ)^k) :
    IsCoprime w (star w) := by
  obtain ⟨a,b,hab⟩ := hprim
  let u : Quad := ⟨2*a,-b⟩
  let v : Quad := ⟨2*a,b⟩
  have hfour : u*w + v*star w = 4 := by
    ext <;> simp [u,v,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> first | linear_combination 4*hab | ring
  have h4p : IsCoprime (4:ℤ) (p:ℤ) := ⟨((p:ℤ)+1)/4,-1,by omega⟩
  obtain ⟨s,t,hst⟩ := h4p.pow_right (n := k)
  refine ⟨(s:Quad)*u+(t:Quad)*star w, (s:Quad)*v, ?_⟩
  calc
    _ = (s:Quad)*(u*w+v*star w)+(t:Quad)*(w*star w) := by ring
    _ = 1 := by rw [hfour, ← Zsqrtd.norm_eq_mul_conj, hn]; exact_mod_cast hst

private lemma unit_sign (u : Quadˣ) : (u:Quad) = 1 ∨ (u:Quad) = -1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (by decide : (-2:ℤ)≤0) (u:Quad)).mpr u.isUnit
  rw [Zsqrtd.norm_def] at hn
  have hi : (u:Quad).im = 0 := by
    by_contra hh
    have hs : 0 < (u:Quad).im^2 := sq_pos_of_ne_zero hh
    nlinarith [sq_nonneg (u:Quad).re]
  rw [hi] at hn
  have hr : (u:Quad).re = 1 ∨ (u:Quad).re = -1 := sq_eq_one_iff.mp (by nlinarith)
  rcases hr with h | h
  · left; ext <;> simp [h,hi]
  · right; ext <;> simp [h,hi]

/-- Extract a k-th root of a primitive element of prime-power norm. -/
theorem primitive_power (p k : ℕ) (w : Quad) (hp : p % 8 = 3)
    (hk : Odd k) (hprim : IsCoprime w.re w.im) (hn : w.norm = (p:ℤ)^k) :
    ∃ z : Quad, z.norm = (p:ℤ) ∧ z^k = w := by
  have hmul : w*star w = (p:Quad)^k := by rw [← Zsqrtd.norm_eq_mul_conj, hn]; push_cast; rfl
  obtain ⟨d, u, hu⟩ := exists_associated_pow_of_mul_eq_pow' (conjugate_coprime w p k hp hprim hn) hmul
  have hroot : ∃ z : Quad, z^k = w := by
    rcases unit_sign u with hu' | hu'
    · exact ⟨d, by simpa [hu'] using hu⟩
    · exact ⟨-d, by rw [hk.neg_pow]; simpa [hu'] using hu⟩
  obtain ⟨z,hz⟩ := hroot
  refine ⟨z,?_,hz⟩
  apply (pow_left_inj₀ (Zsqrtd.norm_nonneg (by decide) z) (by positivity) (by obtain ⟨i,hi⟩ := hk; omega : k ≠ 0)).mp
  change (Zsqrtd.normMonoidHom z)^k = _
  rw [← map_pow, hz]; exact hn

end NormDescent
private lemma power_coordinates (c : ℤ) (p k : ℕ) (hp8 : p % 8 = 3) (hk : Odd k)
    (he : (p : ℤ)^k = 12*c^2+4*c+3) :
    ∃ a : Zsqrtd (-2), a.norm = (p : ℤ) ∧ (a^k).im - (a^k).re = 2 := by
  let w : Zsqrtd (-2) := ⟨2*c-1, 2*c+1⟩
  have hw : IsCoprime w.re w.im := ⟨c,1-c,by dsimp [w]; ring⟩
  have hn : w.norm = (p : ℤ)^k := by rw [he]; dsimp [w, Zsqrtd.norm]; ring
  obtain ⟨a, ha, heq⟩ := primitive_power p k w hp8 hk hw hn
  exact ⟨a, ha, by rw [heq]; dsimp [w]; ring⟩

/-- The two split evaluations at 11 rule out a fifth power with coordinate difference two. -/
theorem excludes5 (z : Zsqrtd (-2)) : (z^5).im - (z^5).re ≠ 2 := by
  intro h
  let t : ZMod 11 := 3
  let F := Zsqrtd.lift (d := -2) (R := ZMod 11) ⟨t, by decide⟩
  let G := Zsqrtd.lift (d := -2) (R := ZMod 11) ⟨-t, by decide⟩
  have e := congrArg (Int.cast : ℤ → ZMod 11) h
  push_cast at e
  have hl : (1-t)*(F (z^5))-4*t = (1+t)*(G (z^5)) := by
    dsimp [F,G,Zsqrtd.lift]
    linear_combination 2*t*e
  have cert : ∀ a b : ZMod 11, (-2)*a^5-12 ≠ 4*b^5 := by decide
  apply cert (F z) (G z)
  simp only [map_pow, t] at hl
  linear_combination hl

theorem seven_forces_491 (z : Zsqrtd (-2)) (p m : ℕ)
    (hp : p.Prime) (hm : 0 < m) (hn : z.norm=(p:ℤ)^m)
    (hd : (z^7).im-(z^7).re=2) : p=491 := by
  letI : Fact (Nat.Prime 491) := ⟨by decide⟩
  let t : ZMod 491 := 94
  let F := Zsqrtd.lift (d := -2) (R := ZMod 491) ⟨t, by decide⟩
  let G := Zsqrtd.lift (d := -2) (R := ZMod 491) ⟨-t, by decide⟩
  let A := F (z^7)
  let B := G (z^7)
  have e := congrArg (Int.cast : ℤ → ZMod 491) hd
  push_cast at e
  have hl : (1-t)*A-4*t = (1+t)*B := by
    dsimp [A,B,F,G,Zsqrtd.lift]
    linear_combination 2*t*e
  have member (x : ZMod 491) : x^7=0 ∨ (x^7)^70=1 := by
    by_cases h : x=0
    · left; simp [h]
    · right; rw [← pow_mul]; exact ZMod.pow_card_sub_one_eq_one h
  have hA : A=0 ∨ A^70=1 := by simpa [A,map_pow] using member (F z)
  have hB : B=0 ∨ B^70=1 := by simpa [B,map_pow] using member (G z)
  have cert : ∀ a : ZMod 491, a^70=1 →
      ((-93*a-376)/95)^70 ≠ 1 := by decide +kernel
  have hab : A*B=0 := by
    rcases hA with hA|hA
    · simp [hA]
    rcases hB with hB|hB
    · simp [hB]
    exfalso
    apply cert A hA
    have hB' : B=(-93*A-376)/95 := by
      apply (eq_div_iff (by decide : (95:ZMod 491)≠0)).mpr
      dsimp [t] at hl
      linear_combination -hl
    rw [← hB']
    exact hB
  have hnorm : A*B = ((z^7).norm:ZMod 491) := by
    dsimp [A,B,F,G,Zsqrtd.lift,Zsqrtd.norm]
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_ofNat]
    have ht : t^2 = (-2:ZMod 491) := by decide
    linear_combination (-((z^7).im:ZMod 491)^2)*ht
  rw [hnorm] at hab
  have heq : (z^7).norm=((p:ℤ)^m)^7 := by
    change Zsqrtd.normMonoidHom (z^7) = _
    rw [map_pow]
    exact congrArg (fun a : ℤ => a^7) hn
  rw [heq] at hab
  push_cast at hab
  have hz : (p:ZMod 491)=0 := by
    exact eq_zero_of_pow_eq_zero (eq_zero_of_pow_eq_zero hab)
  have hdvd := (ZMod.natCast_eq_zero_iff p 491).mp hz
  rcases (Nat.dvd_prime hp).mp hdvd with h|h
  · omega
  · exact h.symm

theorem excludes5Power (c : ℤ) (p k : ℕ) (hp8 : p%8=3) (hk : Odd k)
    (h5 : 5 ∣ k) (he : (p:ℤ)^k=12*c^2+4*c+3) : False := by
  obtain ⟨a,ha,hd⟩ := power_coordinates c p k hp8 hk he
  obtain ⟨m,hm⟩ := h5
  rw [hm,Nat.mul_comm 5 m,pow_mul] at hd
  exact excludes5 _ hd

theorem excludes7Power (c : ℤ) (p k : ℕ) (hp : p.Prime) (hp8 : p%8=3) (hk : Odd k)
    (h7 : 7 ∣ k) (he : (p:ℤ)^k=12*c^2+4*c+3) : False := by
  obtain ⟨a,ha,hd⟩ := power_coordinates c p k hp8 hk he
  obtain ⟨m,hm⟩ := h7
  have hmpos : 0<m := by obtain ⟨i,hi⟩ := hk; omega
  rw [hm,Nat.mul_comm 7 m,pow_mul] at hd
  have hnorm : (a^m).norm=(p:ℤ)^m := by
    change Zsqrtd.normMonoidHom (a^m) = _
    rw [map_pow]
    exact congrArg (fun v : ℤ => v^m) ha
  have hp491 := seven_forces_491 _ p m hp hmpos hnorm hd
  have H : (6*c+1)^2+8=3*(p:ℤ)^k := by linear_combination -3*he
  have Hz := congrArg (Int.cast : ℤ → ZMod 41) H
  push_cast at Hz
  rw [hp491] at Hz
  have he' : ((491:ℕ):ZMod 41) = -1 := by decide
  rw [he',hk.neg_one_pow] at Hz
  have cert : ∀ z : ZMod 41, z^2+8 ≠ 3*(-1) := by decide
  exact cert _ Hz

end A309027

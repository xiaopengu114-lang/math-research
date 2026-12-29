import Height
import Small
import Cube
import Sieve
import Mathlib.Algebra.IsPrimePow

open Real
noncomputable section
namespace A309027

theorem mod8_odd_square (p : ℕ) (hp : Odd p) : (p:ZMod 8)^2=1 := by
  have cert : ∀ a : ZMod 8, a.val % 2=1 → a^2=1 := by decide
  apply cert
  rw [ZMod.val_natCast]
  have h := Nat.odd_iff.mp hp
  omega

theorem odd_power_mod8 (p k : ℕ) (hp : Odd p) (hk : Odd k) :
    (p:ZMod 8)^k=(p:ZMod 8) := by
  obtain ⟨m,hm⟩ := hk
  rw [hm,pow_succ,pow_mul,mod8_odd_square p hp,one_pow,one_mul]

theorem parity (c : ℤ) (p k : ℕ) (hk : 0 < k)
    (he : (p:ℤ)^k=12*c^2+4*c+3) : p%8=3 ∧ Odd k := by
  have h := congrArg (Int.cast : ℤ → ZMod 8) he
  push_cast at h
  have cert : ∀ c : ZMod 8, 12*c^2+4*c+3=3 := by decide
  rw [cert] at h
  have hm : p^k%8=3 := by
    apply (ZMod.natCast_eq_natCast_iff' _ 3 8).mp
    push_cast
    exact h
  have hp : Odd p := by
    by_contra hh
    have hp' := (Nat.not_odd_iff_even.mp hh).pow_of_ne_zero hk.ne'
    have := Nat.even_iff.mp hp'
    omega
  have hko : Odd k := by
    by_contra hh
    obtain ⟨m,hm⟩ := Nat.not_odd_iff_even.mp hh
    rw [show k=2*m by omega,pow_mul,mod8_odd_square p hp,one_pow] at h
    exact (by decide : (1:ZMod 8)≠3) h
  rw [odd_power_mod8 p k hp hko] at h
  exact ⟨(ZMod.natCast_eq_natCast_iff' p 3 8).mp h,hko⟩

theorem base3 (c : ℤ) (k : ℕ) (hk : Odd k) (hbig : 1<k) :
    (3:ℤ)^k ≠ 12*c^2+4*c+3 := by
  intro he
  obtain ⟨m,hm⟩ := hk
  have hm1 : 1≤m := by omega
  let a : ℤ := (3:ℤ)^(m+1)
  let x : ℤ := 6*c+1
  have ha : 9≤a := by
    change (9:ℤ)≤(3:ℤ)^(m+1)
    have h := Nat.pow_le_pow_right (by decide : 1≤3) (show 2≤m+1 by omega)
    exact_mod_cast h
  have heq : a^2 = x^2+8 := by
    dsimp [a,x]
    rw [← pow_mul,show (m+1)*2=k+1 by omega,pow_succ,he]
    ring
  let b := |x|
  have hb0 : 0≤b := abs_nonneg _
  have hb : b^2=x^2 := sq_abs _
  have hgt : b<a := by
    by_contra! h
    have h' := mul_nonneg (show 0≤b-a by omega) (show 0≤b+a by omega)
    nlinarith
  have hprod : (a-b)*(a+b)=8 := by nlinarith
  have hnon := mul_nonneg (show 0≤a-b-1 by omega) (show 0≤a+b by omega)
  nlinarith

theorem largeSieve (x : ℤ) (y q : ℕ) (hq : q.Prime) (hq11 : 11≤q)
    (hy : y%8=3) (hy3 : y%3≠0) (hy11 : 11≤y) (hpow : y^q<2^145) :
    x^2+8 ≠ 3*(y:ℤ)^q := by
  have hq43 : q<43 := by
    by_contra! h
    have h1 := Nat.pow_le_pow_right (by decide : 1≤11) h
    have h2 := Nat.pow_le_pow_left hy11 q
    have h3 : 2^145 ≤ (11:ℕ)^43 := by decide
    omega
  have cert : ∀ q : Fin 43, q.val.Prime → 11≤q.val →
      q.val=11 ∨ q.val=13 ∨ q.val=17 ∨ q.val=19 ∨ q.val=23 ∨ q.val=29 ∨
      q.val=31 ∨ q.val=37 ∨ q.val=41 := by decide
  have hc := cert ⟨q,hq43⟩ hq hq11
  change q=11 ∨ q=13 ∨ q=17 ∨ q=19 ∨ q=23 ∨ q=29 ∨ q=31 ∨ q=37 ∨ q=41 at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have hsmall : y < 16384 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 11
      have h2 : 2^145 ≤ (16384:ℕ)^11 := by decide
      omega
    exact sieveSound 11 2048 ws11 valid11 cert11 x y hy hy3 hy11 hsmall
  · have hsmall : y < 4096 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 13
      have h2 : 2^145 ≤ (4096:ℕ)^13 := by decide
      omega
    exact sieveSound 13 512 ws13 valid13 cert13 x y hy hy3 hy11 hsmall
  · have hsmall : y < 512 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 17
      have h2 : 2^145 ≤ (512:ℕ)^17 := by decide
      omega
    exact sieveSound 17 64 ws17 valid17 cert17 x y hy hy3 hy11 hsmall
  · have hsmall : y < 256 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 19
      have h2 : 2^145 ≤ (256:ℕ)^19 := by decide
      omega
    exact sieveSound 19 32 ws19 valid19 cert19 x y hy hy3 hy11 hsmall
  · have hsmall : y < 128 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 23
      have h2 : 2^145 ≤ (128:ℕ)^23 := by decide
      omega
    exact sieveSound 23 16 ws23 valid23 cert23 x y hy hy3 hy11 hsmall
  · have hsmall : y < 32 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 29
      have h2 : 2^145 ≤ (32:ℕ)^29 := by decide
      omega
    exact sieveSound 29 4 ws29 valid29 cert29 x y hy hy3 hy11 hsmall
  · have hsmall : y < 32 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 31
      have h2 : 2^145 ≤ (32:ℕ)^31 := by decide
      omega
    exact sieveSound 31 4 ws31 valid31 cert31 x y hy hy3 hy11 hsmall
  · have hsmall : y < 16 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 37
      have h2 : 2^145 ≤ (16:ℕ)^37 := by decide
      omega
    exact sieveSound 37 2 ws37 valid37 cert37 x y hy hy3 hy11 hsmall
  · have hsmall : y < 16 := by
      by_contra! h
      have h1 := Nat.pow_le_pow_left h 41
      have h2 : 2^145 ≤ (16:ℕ)^41 := by decide
      omega
    exact sieveSound 41 2 ws41 valid41 cert41 x y hy hy3 hy11 hsmall

theorem exclude_large (c : ℤ) (p k q m : ℕ) (hp : p.Prime) (hp3 : p≠3)
    (hp8 : p%8=3) (hq : q.Prime) (hq11 : 11≤q) (hm : k=q*m) (hmodd : Odd m)
    (he : (p:ℤ)^k=12*c^2+4*c+3) : False := by
  have hp2 : p≠2 := by omega
  have hmpos : 0<m := by obtain ⟨i,hi⟩ := hmodd; omega
  have hk11 : 11≤k := by
    rw [hm]
    exact hq11.trans (Nat.le_mul_of_pos_right _ hmpos)
  have hx : Odd (6*c+1) := ⟨3*c,by ring⟩
  have H : (6*c+1)^2+8=3*(p:ℤ)^k := by linear_combination -3*he
  have hb := heightBound (6*c+1) p k hp hp2 hp3 hk11 hx H
  have hr : (p:ℕ)^k < 2^145 := by
    by_contra! hh
    have hh' : (2:ℝ)^145 ≤ (p:ℝ)^k := by exact_mod_cast hh
    have hlog := Real.log_le_log (by positivity : 0<(2:ℝ)^145) hh'
    rw [Real.log_pow] at hlog
    have hl : 100 < (145:ℝ)*log 2 := by beal_num
    have hlog' : (145:ℝ)*log 2 ≤ log ((p:ℝ)^k) := by simpa using hlog
    exact (not_lt_of_ge (hl.le.trans hlog')) hb
  let y := p^m
  have hy8 : y%8=3 := by
    have ho : Odd p := Nat.odd_iff.mpr (by omega)
    have h1 := odd_power_mod8 p m ho hmodd
    have h2 : y%8=p%8 := by
      apply (ZMod.natCast_eq_natCast_iff' y p 8).mp
      simpa [y] using h1
    omega
  have hy3 : y%3≠0 := by
    intro h
    have hd : 3 ∣ p^m := Nat.dvd_of_mod_eq_zero h
    have hd' := Nat.prime_three.dvd_of_dvd_pow hd
    rcases (Nat.dvd_prime hp).mp hd' with h'|h'
    · omega
    · exact hp3 h'.symm
  have hy11 : 11≤y := by
    have hp11 : 11≤p := by omega
    exact hp11.trans (Nat.le_pow hmpos)
  have heq : y^q=p^k := by dsimp [y]; rw [← pow_mul,hm,Nat.mul_comm]
  have H' : (6*c+1)^2+8=3*(y:ℤ)^q := by
    have hh := congrArg (Nat.cast : ℕ → ℤ) heq
    push_cast at hh
    rw [hh]
    exact H
  exact largeSieve (6*c+1) y q hq hq11 hy8 hy3 hy11 (heq▸hr) H'

/-- The exact OEIS A309027 conjecture, without importing any problem statement. -/
theorem main : ∀ (c : ℤ) (v : ℕ), (v : ℤ) = 12 * c ^ 2 + 4 * c + 3 → IsPrimePow v → v.Prime := by
  intro c v he hv
  obtain ⟨p,k,hp,hk,rfl⟩ := (isPrimePow_nat_iff v).mp hv
  push_cast at he
  by_cases h1 : k=1
  · simpa [h1] using hp
  have hbig : 1<k := by omega
  have ⟨hp8,hodd⟩ := parity c p k hk he
  have hp3 : p≠3 := by
    intro hh
    subst p
    exact base3 c k hodd hbig he
  let q := k.minFac
  have hq : q.Prime := Nat.minFac_prime h1
  obtain ⟨m,hm⟩ := Nat.minFac_dvd k
  change k=q*m at hm
  have hqm : Odd (q*m) := hm ▸ hodd
  have hqodd := (Nat.odd_mul.mp hqm).1
  have hmodd := (Nat.odd_mul.mp hqm).2
  by_cases h3 : q=3
  · have hcube : ((p:ℤ)^m)^3=12*c^2+4*c+3 := by
      rw [← pow_mul,show m*3=k by rw [hm,h3]; omega,he]
    have hM : (3*(6*c+1))^2=(3*(p:ℤ)^m)^3-72 := by
      rw [mul_pow (3:ℤ) ((p:ℤ)^m) 3,hcube]
      ring
    obtain ⟨a,ha⟩ := cubeEven _ _ hM
    omega
  by_cases h5 : q=5
  · exact (excludes5Power c p k hp8 hodd ⟨m,by simpa [h5] using hm⟩ he).elim
  by_cases h7 : q=7
  · exact (excludes7Power c p k hp hp8 hodd ⟨m,by simpa [h7] using hm⟩ he).elim
  have hq11 : 11≤q := by
    have h2 := hq.two_le
    have hodd' := Nat.odd_iff.mp hqodd
    have hnine : q≠9 := by intro h; rw [h] at hq; norm_num at hq
    omega
  exact (exclude_large c p k q m hp hp3 hp8 hq hq11 hm hmodd he).elim

end A309027

theorem OMA.solution : ∀ (c : ℤ) (v : ℕ), (v : ℤ) = 12 * c ^ 2 + 4 * c + 3 → IsPrimePow v → v.Prime :=
  A309027.main

#print axioms OMA.solution


import ExplicitCurve
open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Vojta NumberField Polynomial
open A245046.Ambient A245046.RationalPoint
attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver
attribute [local instance] FieldOfDefinition.num
set_option maxHeartbeats 2000000
noncomputable section
namespace A245046

abbrev R₂ := (RK[X])[X]
def ev (x y : RK) : R₂ →+* RK := (evalRingHom y).comp (evalRingHom (C x))
def sgn (i : Bool) : RK := if i then -1 else 1
def par (i : ℕ) := decide (i % 2 = 1)
theorem parity (i : ℕ) : sgn (par i) = (-1 : RK)^i := by
  conv_rhs => rw [← Nat.mod_add_div i 2]
  simp only [sgn,par,pow_add,pow_mul,neg_one_sq,one_pow,mul_one]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

def G (B : ℕ) (a b : Bool) : R₂ :=
  (X^2 - C (C (sgn a))) * ((C X)^2 - C (C (sgn b))) - 5 * (B : R₂) * X * C X
def boundary (B : ℕ) (a b : Bool) : R₂ := (X * C X) * G B a b

theorem value_boundary (i j B : ℕ) :
    ev (alphaInt^i) (alphaInt^j) (boundary B (par i) (par j)) =
    let x := alphaInt^i
    let y := alphaInt^j
    (x * y) * ((x^2 - (-1)^i) * (y^2 - (-1)^j) - 5 * (B : RK) * x * y) := by
  have hx (x y : RK) : ev x y X = x := by simp [ev]
  have hy (x y : RK) : ev x y (C X) = y := by simp [ev]
  have hz (x y z : RK) : ev x y (C (C z)) = z := by simp [ev]
  simp only [boundary,G,map_mul,map_sub,map_pow,map_ofNat,map_natCast,hx,hy,hz,parity]

def ExplicitSurface : Prop :=
  ∀ B : ℕ, 0 < B → ∃ L : ℝ, ∀ a b : Bool,
  ∃ d : ProjectiveData (structureMap goldenField),
  ∃ c : ModelChart d.model d.D.support (boundary B a b),
    (∀ x y : RK, spMap (incK.comp (ev x y)) ≫ c.j =
      (surfacePoint goldenField (incK x) (incK y)).val ≫ d.model.j) ∧
    ∀ i j : ℕ, 0 < i → i < j → par i = a → par j = b →
      let x := RationalPoint.lift (P₂ i j)
      let H := ((i:ℝ) + j) * Real.log phi / 2
      supp x.val ∉ d.D.support → 2 * H - L ≤ d.adj x ∧ d.ample x ≤ H + L

theorem explicit_surface (setup : Setup) (h : ExplicitSurface) : FieldSurface := by
  intro B hb
  obtain ⟨L,hL⟩ := h B hb
  choose d c hc ht using hL
  let e : Fin 4 ≃ Bool × Bool := Fintype.equivOfCardEq (by decide)
  refine ⟨fun a => d (e a).1 (e a).2, L, ?_⟩
  intro i j hi hij
  refine ⟨e.symm (par i,par j),?_⟩
  simp only [Equiv.apply_symm_apply]
  intro hn
  obtain ⟨hl,hu⟩ := ht (par i) (par j) i j hi hij rfl rfl hn
  refine ⟨hl,hu,?_⟩
  intro w hw
  have hpow (n : ℕ) : incK (alphaInt^n) = alpha^n := map_pow incK alphaInt n
  have hv := at_rational setup (c (par i) (par j)) (P₂ i j) (ev (alphaInt^i) (alphaInt^j))
    (by rw [hc,hpow,hpow]; rfl) w hw
  rw [value_boundary] at hv
  dsimp only at hv
  rw [map_mul] at hv
  have hu' := ((alpha_unit.pow i).mul (alpha_unit.pow j)).map (integerMap (P₂ i j))
  have v := (w.isPrime.mem_or_mem hv).resolve_left
    (fun hz => w.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hz hu'))
  simpa only [map_sub,map_pow,map_mul,map_neg,map_one,map_natCast,map_ofNat] using v

theorem explicit_reduction (v : Truncated) (setup : Setup)
    (s : ExplicitSurface) (c : ExplicitCurve) :
    ∀ n : ℕ, 1 ≤ n → (catalogue n).Finite :=
  fixed_models v (explicit_surface setup s) (explicit_curve setup c)

end A245046
#print axioms A245046.explicit_reduction

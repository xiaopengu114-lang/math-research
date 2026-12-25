import Discriminant

/-!
# A single consistent choice of signs for a whole family

On a finite set change one coordinate at a time, keeping the tuple
algebraically independent. For an arbitrary index set, compactness
of the space of Boolean assignments gives a simultaneous choice.
-/

noncomputable section
namespace MO311485
open Polynomial

/-- True means positive integers. False means negative integers. -/
def side (f : ℤ[X]) (b : Bool) : ℂ := if b then (S f : ℂ) else backward f

variable {ι : Type} {p : ι → ℤ[X]}

theorem choose_coordinate {u : ι → ℂ} (hu : AlgebraicIndependent PiField u)
    (i : ι) {f : ℤ[X]} (hf : Irreducible f) (hd : 2 ≤ f.natDegree)
    (he : u i = bilateral f) :
    ∃ b : Bool, ∀ v : ι → ℂ, v i = side f b → (∀ j, j ≠ i → v j = u j) →
      AlgebraicIndependent PiField v := by
  have hh := (AlgebraicIndependent.iff_transcendental_adjoin_image i).mp hu
  let K := IntermediateField.adjoin PiField (u '' {i}ᶜ)
  have ht : Transcendental K (bilateral f) := by
    rw [← he]
    exact IntermediateField.transcendental_adjoin_iff.mpr hh.2
  have hb : ∃ b : Bool, Transcendental K (side f b) := by
    by_contra! h
    have h1 : IsAlgebraic K (S f : ℂ) := not_not.mp (h true)
    have h2 : IsAlgebraic K (backward f) := not_not.mp (h false)
    obtain ⟨q,hq⟩ := rat_term f 0
    apply ht
    rw [(decomposition hf hd).2,← cast_S hf hd,← hq]
    exact (h1.add h2).add (isAlgebraic_ratCast K q)
  obtain ⟨b,hb⟩ := hb
  refine ⟨b,fun v hv hv' => ?_⟩
  apply (AlgebraicIndependent.iff_transcendental_adjoin_image i).mpr
  constructor
  · rw [show (fun j : {j // j ≠ i} => v j) = (fun j : {j // j ≠ i} => u j) from
        funext fun j => hv' j j.property]
    exact hh.1
  · have hs : v '' {i}ᶜ = u '' {i}ᶜ := Set.image_congr fun j hj => hv' j hj
    rw [hs,hv]
    exact IntermediateField.transcendental_adjoin_iff.mp hb

theorem choose_finite (hf : ∀ i, Irreducible (p i)) (hd : ∀ i, 2 ≤ (p i).natDegree)
    (h : AlgebraicIndependent PiField (fun i => bilateral (p i)))
    (s : Set ι) (hs : s.Finite) :
    ∃ c : ι → Bool, ∃ u : ι → ℂ, AlgebraicIndependent PiField u ∧
      (∀ i ∈ s, u i = side (p i) (c i)) ∧ ∀ i ∉ s, u i = bilateral (p i) := by
  classical
  induction s,hs using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => true,_,h,by simp,fun _ _ => rfl⟩
  | @insert i s hi _ ih =>
    obtain ⟨c,u,hu,hin,hout⟩ := ih
    obtain ⟨b,hb⟩ := choose_coordinate hu i (hf i) (hd i) (hout i hi)
    let c' := Function.update c i b
    let u' := Function.update u i (side (p i) b)
    refine ⟨c',u',hb u' (by simp [u']) (fun j hj => by simp [u',hj]),?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · subst j; simp [u',c']
      · have hjs : j ∈ s := (Set.mem_insert_iff.mp hj).resolve_left he
        simp [u',c',he,hin j hjs]
    · intro j hj
      simp only [Set.mem_insert_iff,not_or] at hj
      simp [u',hj.1,hout j hj.2]

/-- No distinction of degree is needed once the bilateral family is independent. -/
theorem choose_sides (hf : ∀ i, Irreducible (p i)) (hd : ∀ i, 2 ≤ (p i).natDegree)
    (h : AlgebraicIndependent PiField (fun i => bilateral (p i))) :
    ∃ c : ι → Bool, AlgebraicIndependent PiField (fun i => side (p i) (c i)) := by
  classical
  let U (s : Finset ι) : Set (ι → Bool) :=
    {c | AlgebraicIndependent PiField (fun i : s => side (p i) (c i))}
  have hc (s : Finset ι) : IsClosed (U s) := by
    let V : Set (s → Bool) := {b | AlgebraicIndependent PiField (fun i : s => side (p i) (b i))}
    exact (isClosed_discrete V).preimage
      (show Continuous (fun c : ι → Bool => fun i : s => c i) from
        continuous_pi fun i => continuous_apply (i : ι))
  have hn (T : Finset (Finset ι)) : (⋂ s ∈ T, U s).Nonempty := by
    obtain ⟨c,u,hu,hin,_⟩ := choose_finite hf hd h _ (T.biUnion id).finite_toSet
    refine ⟨c,Set.mem_iInter.mpr fun s => Set.mem_iInter.mpr fun hs => ?_⟩
    have he (i : s) : u i = side (p i) (c i) :=
      hin i (Finset.mem_biUnion.mpr ⟨s,hs,i.property⟩)
    change AlgebraicIndependent PiField (fun i : s => side (p i) (c i))
    simp_rw [← he]
    exact hu.comp (fun i : s => (i : ι)) Subtype.val_injective
  obtain ⟨c,hc'⟩ := CompactSpace.iInter_nonempty hc hn
  refine ⟨c,algebraicIndependent_of_finite_type fun s hs => ?_⟩
  have hi : AlgebraicIndependent PiField (fun i : (↑hs.toFinset : Set ι) => side (p i) (c i)) :=
    Set.mem_iInter.mp hc' hs.toFinset
  rw [← hs.coe_toFinset]
  exact hi

theorem quadratic_choices (disc : DiscrepancyStatement)
    (p : ι → ℤ[X]) (hf : ∀ i, Irreducible (p i)) (hd : ∀ i, (p i).natDegree = 2)
    (hdist : ∀ i j, i ≠ j → ¬ IsSquare (delta (p i) * delta (p j))) :
    ∃ c : ι → Bool, AlgebraicIndependent ℚ
      (Sum.elim (fun i => side (p i) (c i)) (fun _ : Unit => (Real.pi : ℂ))) := by
  obtain ⟨c,hc⟩ := choose_sides hf (fun i => (hd i).ge)
    ((quadratic_bilateral_iff disc p hf hd).mpr hdist)
  exact ⟨c,joint_with_pi disc hc⟩

end MO311485

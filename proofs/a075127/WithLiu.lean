import Safe127
import CyclotomicForms.Aligned

/- Use with Chang Liu's project lean-v1.0.0, Lean 4.35.0.
   The local interface test is separate from rebuilding this import. -/
namespace Safe127

theorem fromLiu : Support := by
  intro p x y z e n h5 hp ho hc hd he hn eq ha
  have hs : CyclotomicForms.IsSolution p x y z e n :=
    ⟨hp, ho, hc, hd, he, hn, eq⟩
  exact (CyclotomicForms.Aligned.support h5 hs ha).2.1

theorem h3 : H3 := plain fromLiu
theorem h4 : H4 := twisted fromLiu

#print axioms CyclotomicForms.Aligned.support
#print axioms h3
#print axioms h4
end Safe127

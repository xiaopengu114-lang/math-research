import TriangleReduction
import TrianglePrimeBook
import TriangleEndpoint
import OAI.NumberTheory.Beal.SpectralBound.Inequality
import OAI.NumberTheory.Beal.Cyclic.LocalEstimate
import OAI.NumberTheory.Beal.Cyclic.Bridge

open OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Beal.Cyclic.Brocard
open Real

namespace MO450771

theorem triangle_global : Global Shape.Local :=
  global_of_spectral @Spectral.inequality localBridge

theorem bounded {n k : ℕ}
    (h : n.factorial + 1 = k * (k+1) / 2) : n < 1000000 := by
  by_contra! hn
  obtain ⟨X,hx,hf,hs⟩ := split (by omega) h
  have hh := pair_bound triangle_global (by omega : 21 ≤ n) hs hf
  rw [logHt,max_eq_left (show 1 ≤ X+1 by omega),
    max_eq_right (show X ≤ X+1 by omega)] at hh
  exact not_lt.mpr hh (triangle_endpoint hn hx hf)

#print axioms Spectral.inequality
#print axioms triangle_global
#print axioms bounded
end MO450771

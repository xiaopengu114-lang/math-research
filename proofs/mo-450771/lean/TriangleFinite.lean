import TriangleKernelSound
import TriangleKernel.Certificate

namespace MO450771

theorem finite {n m : ℕ} (hn : 3 ≤ n) (hbound : n < 1000000)
    (h : 8*n.factorial+9 = m^2) : False := by
  have hs := TriangleKernel.Cert.sound TriangleKernel.complete
  have hh := hs (by decide)
  exact hh.2 hn hbound h

#print axioms TriangleKernel.complete
#print axioms finite
end MO450771

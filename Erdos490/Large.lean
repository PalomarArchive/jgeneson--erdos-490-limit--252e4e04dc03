module

public import Erdos490.IntervalMeasure

/-!
# Primes above the variable cutoff
-/

@[expose] public section
noncomputable section
open Real

namespace Erdos490.Transport

/-- The primes in the large-jump part have normalized logarithm in (a,1]. -/
def large (N : ℕ) (a : ℝ) : Finset ℕ :=
  N.primesLE.filter (fun p => a * log N < log p)

end Erdos490.Transport

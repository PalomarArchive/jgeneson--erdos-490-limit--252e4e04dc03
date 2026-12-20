module

public import Erdos490.CDFPoisson
public import Erdos490.CDFVariation
public import Erdos490.FibersVariation

/-!
# Replacing the jump intensity in the mixed density

The estimate is pointwise and uniform in the colorings, the set of small
primes and the argument of the density.
-/

@[expose] public section

namespace Erdos490
open MeasureTheory Set
noncomputable section

theorem mixedDensity_jumpLaw_sub_le (K : ℕ) (R : ℚ → Bool) (i : Bool)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {L : ℝ} (hL : 0 < L)
    {ν τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hτ : ∀ᵐ x ∂τ, 0 ≤ x) {Δ : ℝ}
    (hΔ : ∀ v : ℝ, 0 ≤ v → |ν.real (Ioi v) - τ.real (Ioi v)| ≤ Δ) (t : ℝ) :
    |(∫ x, mixedDensity S K R i L (t - x) ∂jumpLaw ν) -
      ∫ x, mixedDensity S K R i L (t - x) ∂jumpLaw τ| ≤ 2 * L * Δ :=
  integral_sub_le_of_eVariationOn (jumpLaw_cdf_le hν hτ hΔ) (by positivity)
    (mixedDensity_eVariationOn K R i hS hL) t

end
end Erdos490

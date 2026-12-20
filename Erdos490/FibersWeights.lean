module

public import Erdos490.Fibers

/-!
# The reciprocal weights of the allowed large-prime parts
-/

@[expose] public section

namespace Erdos490
open Finset
noncomputable section

/-- The product of reciprocal geometric normalizing factors. -/
def primeProduct (S : Finset ℕ) : ℝ := ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹

/-- The product over primes at most `N`. -/
def mertens (N : ℕ) := primeProduct (N + 1).primesBelow

private def natReciprocal : ℕ →* ℝ where
  toFun := fun n => (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' := by simp [mul_comm]

private theorem natReciprocal_lt_one {p : ℕ} (hp : p.Prime) : ‖natReciprocal p‖ < 1 := by
  change ‖(p : ℝ)⁻¹‖ < 1
  rw [Real.norm_of_nonneg (by positivity)]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)

theorem primeProduct_pos {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) : 0 < primeProduct S := by
  refine prod_pos fun p hp => inv_pos.mpr (sub_pos.mpr ?_)
  exact (le_abs_self _).trans_lt (natReciprocal_lt_one (h p hp))

theorem mertens_pos (N : ℕ) : 0 < mertens N :=
  primeProduct_pos fun _ hp => Nat.prime_of_mem_primesBelow hp

theorem colorProduct_pos (K N : ℕ) (P : ℕ → Bool) (i : Bool) :
    0 < primeProduct (colorPrimes K N P i) :=
  primeProduct_pos fun _ hp => (mem_colorPrimes.mp hp).2.1

theorem hasSum_reciprocals {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    HasSum (fun d : Nat.factoredNumbers S => ((d : ℕ) : ℝ)⁻¹) (primeProduct S) := by
  have hs := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    natReciprocal_lt_one S).2
  rw [filter_eq_self.mpr h] at hs
  exact hs

theorem hasSum_smooth (K : ℕ) :
    HasSum (fun d : Nat.smoothNumbers (K+1) => ((d : ℕ) : ℝ)⁻¹) (mertens K) :=
  (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    natReciprocal_lt_one (K+1)).2

theorem hasSum_color (K N : ℕ) (P : ℕ → Bool) (i : Bool) :
    HasSum (fun d : Nat.factoredNumbers (colorPrimes K N P i) => ((d : ℕ) : ℝ)⁻¹)
      (primeProduct (colorPrimes K N P i)) :=
  hasSum_reciprocals fun _ hp => (mem_colorPrimes.mp hp).2.1

theorem hasSum_colorWeights (K N : ℕ) (P : ℕ → Bool) (i : Bool) :
    HasSum (fun d : Nat.factoredNumbers (colorPrimes K N P i) =>
      ((d : ℕ) : ℝ)⁻¹ / primeProduct (colorPrimes K N P i)) 1 := by
  simpa only [div_self (colorProduct_pos K N P i).ne'] using
    (hasSum_color K N P i).div_const (primeProduct (colorPrimes K N P i))

theorem colorProduct_mul {K N : ℕ} (h : K ≤ N) (P : ℕ → Bool) :
    primeProduct (colorPrimes K N P true) * primeProduct (colorPrimes K N P false) =
      mertens N / mertens K := by
  have hd : Disjoint (colorPrimes K N P true) (colorPrimes K N P false) := by
    rw [disjoint_left]
    intro p hp hp'
    have h₁ := (mem_colorPrimes.mp hp).2.2.2
    have h₂ := (mem_colorPrimes.mp hp').2.2.2
    rw [h₁] at h₂
    contradiction
  have hd' : Disjoint (colorPrimes K N P true ∪ colorPrimes K N P false)
      (K+1).primesBelow := by
    rw [disjoint_left]
    simp only [mem_union, mem_colorPrimes, Nat.mem_primesBelow]
    grind
  have he : (colorPrimes K N P true ∪ colorPrimes K N P false) ∪
      (K+1).primesBelow = (N+1).primesBelow := by
    ext p
    simp only [mem_union, mem_colorPrimes, Nat.mem_primesBelow]
    cases P p <;> grind
  rw [eq_div_iff (mertens_pos K).ne']
  unfold mertens primeProduct
  rw [← prod_union hd, ← prod_union hd', he]

end
end Erdos490

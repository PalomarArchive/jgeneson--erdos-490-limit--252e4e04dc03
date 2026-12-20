module

public import Erdos490.FibersPoisson

/-!
# Uniform error of the Poisson replacement

Summing the one-prime costs over primes above `exp (√L)` costs at most
`2L exp (-√L)`. The bound is independent of the cutoff and the colors.
-/

@[expose] public section

namespace Erdos490
open Finset Real MeasureTheory Filter Topology
noncomputable section

private theorem reciprocal_sq_bound {n : ℕ} (hn : 0 < n) :
    ((n : ℝ)⁻¹)^2 ≤ 2 * ((n : ℝ)⁻¹ - ((n+1 : ℕ) : ℝ)⁻¹) := by
  have h : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [Nat.cast_succ]
  field_simp
  linarith

theorem sum_reciprocal_sq_le {T : Finset ℕ} {r : ℝ}
    (hT : ∀ p ∈ T, exp r < p) :
    (∑ p ∈ T, ((p : ℝ)⁻¹)^2) ≤ 2 * exp (-r) := by
  let m := ⌊exp r⌋₊ + 1
  let n := T.sup id + m + 1
  have hmn : m ≤ n := by unfold n; omega
  have hs : T ⊆ Ico m n := by
    intro p hp
    have h : p ≤ T.sup id := le_sup (f := id) hp
    exact mem_Ico.mpr ⟨(Nat.floor_lt (exp_pos _).le).mpr (hT p hp), by unfold n; omega⟩
  have hm : exp r < (m : ℝ) := by
    rw [← Nat.floor_lt (exp_pos _).le]
    exact Nat.lt_succ_self _
  calc
    _ ≤ ∑ p ∈ Ico m n, ((p : ℝ)⁻¹)^2 :=
      sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => sq_nonneg _
    _ ≤ ∑ p ∈ Ico m n, 2 * ((p : ℝ)⁻¹ - ((p+1 : ℕ) : ℝ)⁻¹) := by
      exact sum_le_sum fun p hp =>
        reciprocal_sq_bound (lt_of_lt_of_le (Nat.succ_pos _) (mem_Ico.mp hp).1)
    _ = 2 * ((m : ℝ)⁻¹ - (n : ℝ)⁻¹) := by
      rw [← mul_sum, sum_Ico_eq_sub _ hmn, sum_range_sub' (fun p : ℕ => (p : ℝ)⁻¹),
        sum_range_sub' (fun p : ℕ => (p : ℝ)⁻¹)]
      ring
    _ ≤ _ := by
      rw [exp_neg]
      exact mul_le_mul_of_nonneg_left
        ((sub_le_self _ (by positivity)).trans (inv_anti₀ (exp_pos r) hm.le)) (by norm_num)

theorem poisson_error_tendsto :
    Tendsto (fun L : ℝ => 2 * exp (-√L) * L) atTop (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp
    Real.tendsto_sqrt_atTop).const_mul 2
  rw [mul_zero] at h
  exact h.congr' (by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    simp only [Function.comp_apply, sq_sqrt hL]
    ring)

variable (K : ℕ) (R : ℚ → Bool) (i : Bool)

/-- Exact cutoff and uniform error in the first step of the approximation
by intervals. -/
theorem poisson_at_cutoff {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p)
    {L : ℝ} (hL : 0 < L) (r t : ℝ) :
    |mixedDensity S K R i L t -
      (∫ x, mixedDensity (S.filter fun p : ℕ => log p ≤ r) K R i L (t-x)
        ∂jumpLaw (primeIntensity (S.filter fun p : ℕ => r < log p) L))| ≤
        2 * exp (-r) * L := by
  let U := S.filter fun p : ℕ => log p ≤ r
  let V := S.filter fun p : ℕ => r < log p
  have hu : ∀ p ∈ U, Nat.Prime p := fun p hp => h p (mem_filter.mp hp).1
  have hv : ∀ p ∈ V, Nat.Prime p := fun p hp => h p (mem_filter.mp hp).1
  have hd : Disjoint U V := disjoint_left.mpr
    (fun _ hu hv => (mem_filter.mp hv).2.not_ge (mem_filter.mp hu).2)
  have he : U ∪ V = S := by
    ext p
    simp only [U, V, mem_union, mem_filter]
    grind
  have ht := mixedDensity_poisson K R i hu hv hd hL t
  rw [he, ← sum_mul] at ht
  refine ht.trans (mul_le_mul_of_nonneg_right (sum_reciprocal_sq_le ?_) hL.le)
  intro p hp
  exact (lt_log_iff_exp_lt (Nat.cast_pos.mpr (hv p hp).pos)).mp (mem_filter.mp hp).2

theorem poisson_replacement {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p)
    {L : ℝ} (hL : 0 < L) (t : ℝ) :
    |mixedDensity S K R i L t -
      (∫ x, mixedDensity (S.filter fun p : ℕ => log p ≤ √L) K R i L (t-x)
        ∂jumpLaw (primeIntensity (S.filter fun p : ℕ => √L < log p) L))| ≤
        2 * exp (-√L) * L := by
  exact poisson_at_cutoff K R i h hL _ t

end
end Erdos490

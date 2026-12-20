module

public import Erdos490.PrimesLaplace
public import Erdos490.PrimesTauberian
public import Erdos490.TauberianFourier

/-!
# Prime reciprocal estimates on arbitrary logarithmic intervals

The Tauberian argument gives convergence of the log-weighted prime
error. Partial summation and a floor estimate allow a real lower
endpoint in the resulting reciprocal-prime bound.
-/

@[expose] public section

namespace Erdos490.Primes

open Finset Filter Real
open scoped Topology

theorem centered_limit : Tendsto centered atTop (𝓝 0) :=
  tauberian centered_measurable centered_bounded centered_slow
    (fourier_decay centered_measurable centered_bounded centered_neg
       boundary_continuous centered_transform)

theorem weightedError_limit : ∃ c, Tendsto weightedError atTop (𝓝 c) :=
  weightedError_limit_of_centered centered_limit

theorem reciprocal_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M ≥ N, |reciprocalError M - reciprocalError N| ≤ ε / log N := by
  obtain ⟨c,hc⟩ := weightedError_limit
  exact reciprocalError_small_of_weighted hc hε

private theorem reciprocal_filter {x : ℝ} {N : ℕ} (h : ⌊exp x⌋₊ ≤ N) :
    (∑ p ∈ N.primesLE with x < log (p : ℕ), (p : ℝ)⁻¹) =
    (∑ p ∈ N.primesLE, (p : ℝ)⁻¹) - ∑ p ∈ (⌊exp x⌋₊).primesLE, (p : ℝ)⁻¹ := by
  have hf : N.primesLE.filter (fun p => ¬ x < log (p : ℕ)) = (⌊exp x⌋₊).primesLE := by
    ext p
    simp only [mem_filter, Nat.mem_primesLE, not_lt]
    by_cases hp : p.Prime
    · have hp' : 0 < (p : ℝ) := by exact_mod_cast hp.pos
      rw [log_le_iff_le_exp hp', ← Nat.le_floor_iff' hp.ne_zero]
      exact ⟨fun hh => ⟨hh.2, hp⟩, fun hh => ⟨⟨hh.1.trans h, hp⟩, hh.1⟩⟩
    · simp [hp]
  rw [eq_sub_iff_add_eq, ← hf]
  exact sum_filter_add_sum_filter_not _ _ _

/-- The error is uniform even when the log interval is very short. -/
theorem reciprocal_real (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (N : ℕ) (x : ℝ), L ≤ x → x ≤ log N →
      |(∑ p ∈ N.primesLE with x < log (p : ℕ), (p : ℝ)⁻¹) - (log (log N) - log x)| ≤ ε / x := by
  have ht : Tendsto (fun x : ℝ => ⌊exp x⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp tendsto_exp_atTop
  have hi : Tendsto (fun x : ℝ => (⌊exp x⌋₊ : ℝ)⁻¹) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp ht).inv_tendsto_atTop
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨L,hL⟩ := eventually_atTop.mp
    ((ht.eventually (reciprocal_small hε')).and (hi.eventually (gt_mem_nhds hε')))
  filter_upwards [eventually_ge_atTop L, eventually_ge_atTop 2] with A hA hA'
  intro N x hx hxN
  have hx' : 0 < x := by linarith
  have hn : 0 < (N : ℝ) := by
    by_contra! h
    rw [le_antisymm h N.cast_nonneg, log_zero] at hxN
    linarith
  let n := ⌊exp x⌋₊
  have hnN : n ≤ N := by
    simpa [n, exp_log hn] using Nat.floor_mono (exp_le_exp.mpr hxN)
  obtain ⟨her,hi'⟩ := hL x (hA.trans hx)
  have h₁ := her N hnN
  have h₂ := floor_log_error hx'.le
  have h₃ : (n : ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast Nat.floor_pos.mpr (one_le_exp_iff.mpr hx'.le))
  have h₄ : x / 2 ≤ log n := by unfold n at *; linarith [h₂.2]
  have hl : 0 < log n := by linarith
  have hh : |log x - log (log n)| ≤ (ε / 4) / log n := by
    rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hl (by unfold n; linarith [h₂.1]))),
      ← log_div hx'.ne' hl.ne']
    refine (log_le_sub_one_of_pos (div_pos hx' hl)).trans ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hl, add_mul, div_mul_cancel₀ _ hl.ne', one_mul]
    unfold n
    linarith [h₂.2]
  rw [reciprocal_filter hnN]
  have he : (∑ p ∈ N.primesLE, (p : ℝ)⁻¹) - (∑ p ∈ n.primesLE, (p : ℝ)⁻¹) -
      (log (log N) - log x) =
      (reciprocalError N - reciprocalError n) + (log x - log (log n)) := by
    unfold reciprocalError
    ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add h₁ hh).trans ?_)
  rw [← add_div, div_le_div_iff₀ hl hx']
  nlinarith [mul_le_mul_of_nonneg_left h₄ hε.le]

end Erdos490.Primes

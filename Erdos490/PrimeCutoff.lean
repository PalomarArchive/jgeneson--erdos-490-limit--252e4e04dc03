module

public import Erdos490.Large

/-!
# A slowly decreasing cutoff for the large primes

For each fixed a the reciprocal-prime estimate with ε = a² gives
an error of at most a / log N. A diagonal choice lets a tend to zero
while keeping the lower threshold at least √(log N).
-/

@[expose] public section
noncomputable section
open Real Filter Set MeasureTheory Topology

namespace Erdos490.Transport

theorem large_tail {N : ℕ} (hN : 0 < log N) (a v : ℝ) :
    (primeIntensity (large N a) (log N)).real (Ioi v) =
      ∑ p ∈ N.primesLE with max a v * log N < log (p : ℕ), (p : ℝ)⁻¹ := by
  rw [prime_real, large, Finset.sum_filter, Finset.sum_filter]
  simp only [mem_Ioi, lt_div_iff₀ hN, max_mul_of_nonneg _ _ hN.le, max_lt_iff, ite_and]

private lemma all_tails {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {ε : ℝ} (hn : ν.real (Ioi 1) = 0)
    (h : ∀ v : ℝ, v ≤ 1 → |μ.real (Ioi v) - ν.real (Ioi v)| ≤ ε) (v : ℝ) :
    |μ.real (Ioi v) - ν.real (Ioi v)| ≤ ε := by
  rcases le_total v 1 with hv | hv
  · exact h v hv
  have hn' : ν.real (Ioi v) = 0 :=
    le_antisymm ((measureReal_mono (Ioi_subset_Ioi hv)).trans_eq hn) measureReal_nonneg
  have h₁ := h 1 le_rfl
  rw [hn, sub_zero, abs_of_nonneg measureReal_nonneg] at h₁
  rw [hn', sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Ioi_subset_Ioi hv)).trans h₁

private lemma diagonal {P : ℕ → ℕ → Prop} (h : ∀ k, ∀ᶠ N in atTop, P k N) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧ ∀ᶠ N in atTop, P (j N) N := by
  classical
  refine ⟨fun N => Nat.findGreatest (fun k => P k N) N, ?_, ?_⟩
  · refine tendsto_atTop.2 fun k => ?_
    filter_upwards [eventually_ge_atTop k, h k] with N hk hp
    exact Nat.le_findGreatest hk hp
  · filter_upwards [h 0] with N hp
    exact Nat.findGreatest_spec (P := fun k => P k N) (Nat.zero_le N) hp

theorem cutoff
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ L : ℝ in atTop, ∀ (N : ℕ) (x : ℝ),
      L ≤ x → x ≤ log N →
      |(∑ p ∈ N.primesLE with x < log (p : ℕ), (p:ℝ)⁻¹) - (log (log N) - log x)| ≤ ε / x) :
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ∃ ha : 0 < a N,
      a N ≤ 1 ∧ √(log N) ≤ a N * log N ∧ ∀ v : ℝ,
      |(primeIntensity (large N (a N)) (log N)).real (Ioi v) -
        (refMeasure ha).real (Ioi v)| ≤ a N / log N := by
  let b (k : ℕ) : ℝ := 1 / (k+1:ℝ)
  have hb : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlog : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have fixed (k : ℕ) : ∀ᶠ N : ℕ in atTop, ∃ ha : 0 < b k,
      b k ≤ 1 ∧ √(log N) ≤ b k * log N ∧ ∀ v : ℝ,
      |(primeIntensity (large N (b k)) (log N)).real (Ioi v) -
        (refMeasure ha).real (Ioi v)| ≤ b k / log N := by
    have hp : 0 < b k := by unfold b; positivity
    have hp' : 0 < (b k)^2 := by positivity
    have h₁ : b k ≤ 1 := by
      unfold b
      exact div_le_self zero_le_one (by simp)
    filter_upwards [hlog.eventually (eventually_gt_atTop 0),
      (hlog.const_mul_atTop hp').eventually (eventually_ge_atTop 1),
      (hlog.const_mul_atTop hp).eventually (h _ hp')] with N hN hl ht
    refine ⟨hp,h₁,?_,all_tails ?_ ?_⟩
    · rw [sqrt_le_iff, mul_pow, pow_two (log N), ← mul_assoc]
      exact ⟨by positivity, le_mul_of_one_le_left hN.le hl⟩
    · rw [ref_tail hp h₁ le_rfl, max_eq_right h₁, log_one, neg_zero]
    · intro v hv
      let m := max (b k) v
      have hm : b k ≤ m := le_max_left _ _
      have hm' : m ≤ 1 := max_le h₁ hv
      have hm₀ : 0 < m := hp.trans_le hm
      have hx := ht N (m * log N) (by gcongr) (mul_le_of_le_one_left hN.le hm')
      rw [log_mul hm₀.ne' hN.ne', show log (log N) - (log m + log (log N)) = -log m by ring] at hx
      rw [large_tail hN, ref_tail hp h₁ hv]
      apply hx.trans
      rw [div_le_div_iff₀ (by positivity) hN, pow_two, ← mul_assoc]
      gcongr
  obtain ⟨j,hj,hj'⟩ := diagonal fixed
  exact ⟨b ∘ j, hb.comp hj, hj'⟩

end Erdos490.Transport

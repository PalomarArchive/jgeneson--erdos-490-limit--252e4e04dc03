module

public import Erdos490.IntervalColors
public import Erdos490.PrimeCutoff
public import Erdos490.PrimesFinal
public import Erdos490.TargetEstimates
public import Erdos490.Transfer

/-!
# The comparison of two table sizes

The same cutoff works in both directions. At the old size the intervals
can vary with the prime coloring. At the new size the red intervals have
already been fixed, so we may let the threshold depend on their number.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter Topology

namespace Erdos490

open Transport

/-- Lemma 12. One can keep the coloring of the small ratios fixed. -/
theorem transfers : Transfers := by
  obtain ⟨a,ha,good⟩ := cutoff Primes.reciprocal_real
  have hp : ∀ᶠ N : ℕ in atTop, 0 < a N := good.mono fun _ h => h.choose
  have hr : ∀ᶠ N : ℕ in atTop, √(log N) ≤ a N * log N :=
    good.mono fun _ h => h.choose_spec.2.1
  have hL : Tendsto (fun N : ℕ => log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hk (K : ℕ) : ∀ᶠ N : ℕ in atTop, log K ≤ a N * log N := by
    filter_upwards [hr, (tendsto_sqrt_atTop.comp hL).eventually (eventually_ge_atTop (log K))]
      with N hN h
    exact le_trans h hN
  apply transfers_of_approx ha hp
  · intro K hK η hη
    filter_upwards [good, hk K, mixed_targets_eventually ha hr hK (le_refl 1) hη]
      with N hn hkn h
    intro P R
    obtain ⟨h₀,h₁,_,he⟩ := hn
    obtain ⟨C,hm,hc,he'⟩ := assign_intervals h₀ he h₁ P
    refine ⟨C,hc,fun i => ⟨(he' i).1,(he' i).2,(h P R i (C i) ?_).1⟩⟩
    intro v _
    rw [colored_large hkn]
    exact hm i v
  · intro K hK η hη R r s d hd hs
    have hb : 1 ≤ 2 + intervalCost s.card := by linarith [intervalCost_nonneg s.card]
    filter_upwards [good, hk K, hL.eventually (eventually_gt_atTop 0),
      ha.eventually (gt_mem_nhds hd), mixed_targets_eventually ha hr hK hb hη]
      with X hx hkx hpos hx' h
    obtain ⟨h₀,_,_,he⟩ := hx
    have hs' : intervals s ⊆ Ioc (a X) 1 := fun _ hu => ⟨hx'.trans (hs hu).1,(hs hu).2⟩
    obtain ⟨Q,C,hm,her,heb⟩ := read_intervals h₀ he hpos r hs'
    refine ⟨Q,C,her,heb,fun i => (h Q R i (C i) ?_).2⟩
    intro v _
    rw [colored_large hkx]
    exact hm i v

/-- Theorem 1. The limit is a positive real number. -/
theorem positive_limit : ∃ c : ℝ, 0 < c ∧ Tendsto normalized atTop (𝓝 c) :=
  convergence_of_transfer transfers

end Erdos490

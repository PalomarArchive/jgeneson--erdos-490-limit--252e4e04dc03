module

public import Erdos490.Lower
public import Erdos490.BlocksUpper
public import Erdos490.FibersDensity

/-!
# Passing from separated pairs to the full maximum

The finite approximation and both order bounds are unconditional.
The last lemma applies the comparison proved in Passage to the two bounds.
-/

@[expose] public section

noncomputable section

namespace Erdos490

open Finset Filter Real Topology

/-- The exact expression in Section 3, before replacing the product over
primes by its asymptotic equivalent. -/
def densityProduct (K N : ℕ) (P : ℕ → Bool) (R : ℚ → Bool) : ℝ :=
  mertens N / log N * (fiberMass K R true * fiberMass K R false / mertens K) *
    colorDensity K N P R true 1 * colorDensity K N P R false 1

theorem densityProduct_le {K N : ℕ} (hKN : K ≤ N) (hN : 1 < N)
    (P : ℕ → Bool) (R : ℚ → Bool) : densityProduct K N P R ≤ normalized N := by
  obtain ⟨A, B, ha, hb, had, _, e, f⟩ := colorSize_attained K N P R
  rw [densityProduct, ← colorSize_factor hKN hN, ← e, ← f, normalized]
  gcongr
  exact le_M ha hb had

theorem eventual_lower : ∀ᶠ N in atTop, (1 / 256 : ℝ) ≤ normalized N := by
  filter_upwards [lower_bound, eventually_gt_atTop 1] with N h hN
  have hl : 0 < log N := log_pos (by exact_mod_cast hN)
  rw [normalized, le_div_iff₀ (by positivity)]
  exact (div_le_iff₀ hl).mp h

/-- Arbitrarily little is lost by optimizing the independent fibers. The
same cutoff works for every sufficiently large table size. -/
theorem approximate_by_colors {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∃ P R, (∀ r : ℚ, R r⁻¹ = R r) ∧ normalized N ≤ densityProduct K N P R + ε := by
  obtain ⟨C, hC, hub⟩ := upper_bound
  let δ := min (1/2) (ε / (2*C))
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : 0 ≤ 1 - δ := by linarith [show δ ≤ 1/2 from min_le_left _ _]
  have h₂ : δ * (2*C) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [separate_large_primes (c := 1 / 256) (by norm_num) hd] with K sep
  filter_upwards [lower_bound, eventually_gt_atTop 1, eventually_ge_atTop K] with N hn hn' hk
  obtain ⟨A, B, ha, hb, had, hm⟩ := M_attained N
  obtain ⟨U, V, hu, hv, hs, hU, hV⟩ :=
    sep N hn' A B ha hb had (hm ▸ hn)
  have huv : Admissible U V := by
    intro a ha' b hb' x hx y hy
    exact had a (hu ha') b (hv hb') x (hu hx) y (hv hy)
  obtain ⟨P, R, hr, fitA, fitB⟩ := exists_fits (hu.trans ha) (hv.trans hb) huv hs
  have hP := fitA.card_le
  have hR := fitB.card_le
  refine ⟨P, R, hr, ?_⟩
  have cmp : (1-δ)^2 * normalized N ≤ densityProduct K N P R := by
    rw [densityProduct, ← colorSize_factor hk hn', normalized, hm]
    have u := hU.trans (Nat.cast_le.mpr hP)
    have v := hV.trans (Nat.cast_le.mpr hR)
    have h := mul_le_mul u v (by positivity) (by positivity)
    rw [← mul_div_assoc, ← mul_assoc, show
        (1-δ)^2 * ((#A : ℝ) * #B) = (1-δ) * #A * ((1-δ) * #B) by ring]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h (log_natCast_nonneg N)) (by positivity)
  have nn : 0 ≤ normalized N := div_nonneg
    (mul_nonneg (M_nonneg N) (log_natCast_nonneg N)) (sq_nonneg _)
  linarith only [h₂, cmp, mul_nonneg (sq_nonneg δ) nn,
    mul_le_mul_of_nonneg_left (hub N) hd.le]

/-- The comparison in the last section of the paper. It suffices to move
the density product between sizes while keeping the ratio colors fixed.
The threshold on X can depend on the old size and both colorings. -/
def Transfers : Prop :=
  ∀ K : ℕ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
    ∀ (P : ℕ → Bool) (R : ℚ → Bool), (∀ r : ℚ, R r⁻¹ = R r) → ∀ᶠ X : ℕ in atTop, ∃ Q,
      densityProduct K N P R ≤ densityProduct K X Q R + ε

/-- The comparison of sizes implies convergence. -/
theorem convergence_of_transfer (ht : Transfers) :
    ∃ c : ℝ, 0 < c ∧ Tendsto normalized atTop (𝓝 c) := by
  obtain ⟨C, _, hu⟩ := upper_bound
  have hup := isBoundedUnder_of_eventually_le (f := atTop) (Eventually.of_forall hu)
  have hlo := isBoundedUnder_of_eventually_ge eventual_lower
  have hpos := le_liminf_of_le hup.isCoboundedUnder_ge eventual_lower
  refine ⟨liminf normalized atTop, lt_of_lt_of_le (by norm_num) hpos,
    tendsto_of_le_liminf_of_limsup_le le_rfl ?_ hup hlo⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨K, hK, hk⟩ := ((approximate_by_colors (half_pos hε)).and (eventually_ge_atTop 2)).exists
  have htr := ht K hk
  apply limsup_le_of_le hlo.isCoboundedUnder_le
  filter_upwards [hK, htr (ε/2) (half_pos hε)] with N hN hmove
  obtain ⟨P, R, hr, hnear⟩ := hN
  rw [← sub_le_iff_le_add]
  apply le_liminf_of_le hup.isCoboundedUnder_ge
  filter_upwards [hmove P R hr, eventually_ge_atTop K, eventually_gt_atTop 1] with X hX hk hx
  obtain ⟨Q, hQ⟩ := hX
  linarith [densityProduct_le hk hx Q R]

end Erdos490

module

public import Erdos490.FibersDensity

/-!
# Variation of the smooth profile and its harmonic mixtures

The cumulative mass of jumps bounds every increase of the profile. Subtracting
the profile from twice this cumulative mass gives an increasing function
whose increments dominate the absolute increments of the profile.
-/

@[expose] public section

namespace Erdos490
open Real Finset
noncomputable section

variable (K : ℕ) (R : ℚ → Bool) (i : Bool)

private def jumpMass (t : ℝ) : ℝ :=
  ∑ n ∈ range (⌊exp t⌋₊ + 1), fiberJump K R i n * (n : ℝ)⁻¹

private theorem jumpMass_mono : Monotone (jumpMass K R i) := by
  intro x y hxy
  have h : ⌊exp x⌋₊ ≤ ⌊exp y⌋₊ := Nat.floor_mono (exp_le_exp.mpr hxy)
  exact sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h))
    (fun n _ _ => mul_nonneg (fiberJump_nonneg K R i n) (by positivity))

private theorem jumpMass_le (t : ℝ) : jumpMass K R i t ≤ fiberMass K R i := by
  rw [fiberMass_eq]
  exact (fiberJump_summable K R i).sum_le_tsum _
    (fun n _ => mul_nonneg (fiberJump_nonneg K R i n) (by positivity))

private theorem jumpTerm_le {n : ℕ} {t : ℝ} (hn : n ∈ range (⌊exp t⌋₊ + 1)) :
    exp (-t) * fiberJump K R i n ≤ fiberJump K R i n * (n : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hp
  · simp
  · rw [mul_comm, exp_neg]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity)
      ((Nat.le_floor_iff (exp_pos t).le).mp (mem_range_succ_iff.mp hn))) (fiberJump_nonneg K R i n)

private theorem profile_le_jumpMass (t : ℝ) : fiberProfile K R i t ≤ jumpMass K R i t := by
  rw [fiberProfile, ← sum_fiberJump, mul_sum]
  exact sum_le_sum fun _ hn => jumpTerm_le K R i hn

private theorem profile_sub_le {x y : ℝ} (hxy : x ≤ y) :
    fiberProfile K R i y - fiberProfile K R i x ≤ jumpMass K R i y - jumpMass K R i x := by
  have h : ⌊exp x⌋₊ ≤ ⌊exp y⌋₊ := Nat.floor_mono (exp_le_exp.mpr hxy)
  have hr := range_mono (Nat.succ_le_succ h)
  calc
    _ ≤ exp (-y) * ((fiberSize K R i ⌊exp y⌋₊ : ℝ) - fiberSize K R i ⌊exp x⌋₊) := by
      rw [mul_sub]
      exact sub_le_sub_left (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg hxy))
        (by positivity)) _
    _ ≤ _ := by
      unfold jumpMass
      rw [← sum_fiberJump, ← sum_fiberJump K R i ⌊exp x⌋₊, ← sum_sdiff_eq_sub hr,
        ← sum_sdiff_eq_sub hr, mul_sum]
      exact sum_le_sum fun n hn => jumpTerm_le K R i (mem_sdiff.mp hn).1

private def control (t : ℝ) := 2 * jumpMass K R i t - fiberProfile K R i t

private theorem abs_profile_sub_le {x y : ℝ} (hxy : x ≤ y) :
    |fiberProfile K R i y - fiberProfile K R i x| ≤ control K R i y - control K R i x := by
  have h := profile_sub_le K R i hxy
  have h' := jumpMass_mono K R i hxy
  unfold control
  rw [abs_le]
  constructor <;> linarith

theorem fiberProfile_variation {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ) :
    ∑ j ∈ range n, |fiberProfile K R i (u (j+1)) - fiberProfile K R i (u j)| ≤
      2 * fiberMass K R i := by
  calc
    _ ≤ ∑ j ∈ range n, (control K R i (u (j+1)) - control K R i (u j)) :=
      sum_le_sum fun j _ => abs_profile_sub_le K R i (hu (Nat.le_succ j))
    _ = control K R i (u n) - control K R i (u 0) :=
      sum_range_sub (fun j => control K R i (u j)) n
    _ ≤ _ := by
      unfold control
      linarith [profile_le_jumpMass K R i (u 0), fiberProfile_nonneg K R i (u 0),
        fiberProfile_nonneg K R i (u n), jumpMass_le K R i (u n)]

theorem fiberProfile_eVariationOn :
    eVariationOn (fiberProfile K R i) Set.univ ≤ ENNReal.ofReal (2 * fiberMass K R i) := by
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (fiberProfile_variation K R i hu n)



variable {S : Finset ℕ}

theorem mixedProfile_variation (h : ∀ p ∈ S, Nat.Prime p)
    {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ) :
    ∑ j ∈ range n, |mixedProfile S K R i (u (j+1)) - mixedProfile S K R i (u j)| ≤
      primeProduct S * (2 * fiberMass K R i) := by
  let f := fun (j : ℕ) (d : Nat.factoredNumbers S) =>
    ((d : ℕ) : ℝ)⁻¹ * fiberProfile K R i (u j - log (d : ℕ))
  let g := fun (j : ℕ) (d : Nat.factoredNumbers S) => |f (j+1) d - f j d|
  have hf (j) : Summable (f j) := mixedProfile_summable K R i h _
  have hg (j) : Summable (g j) := ((hf (j+1)).sub (hf j)).abs
  have hj (d : Nat.factoredNumbers S) :
      ∑ j ∈ range n, g j d ≤ ((d : ℕ) : ℝ)⁻¹ * (2 * fiberMass K R i) := by
    have hm : Monotone (fun j => u j - log (d : ℕ)) := fun _ _ h => sub_le_sub (hu h) le_rfl
    simp only [g, f, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((d : ℕ) : ℝ)⁻¹),
      ← mul_sum]
    exact mul_le_mul_of_nonneg_left (fiberProfile_variation K R i hm n) (by positivity)
  have hs := (hasSum_reciprocals h).mul_right (2 * fiberMass K R i)
  have ha := Summable.of_nonneg_of_le
    (fun d => sum_nonneg (fun j _ => abs_nonneg (f (j+1) d - f j d))) hj hs.summable
  calc
    _ ≤ ∑ j ∈ range n, ∑' d, g j d := by
      refine sum_le_sum fun j _ => ?_
      change |(∑' d, f (j+1) d) - ∑' d, f j d| ≤ _
      rw [← (hf (j+1)).tsum_sub (hf j)]
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (((hf (j+1)).sub (hf j)).norm)
    _ = ∑' d, ∑ j ∈ range n, g j d := (Summable.tsum_finsetSum (fun j _ => hg j)).symm
    _ ≤ _ := (ha.tsum_le_tsum hj hs.summable).trans_eq hs.tsum_eq

/-- The normalized mixture has variation at most twice the logarithmic scale,
independently of the cutoff, the prime set and the ratio coloring. -/
theorem mixedDensity_variation (h : ∀ p ∈ S, Nat.Prime p) {L : ℝ} (hL : 0 < L)
    {u : ℕ → ℝ} (hu : Monotone u) (n : ℕ) :
    ∑ j ∈ range n, |mixedDensity S K R i L (u (j+1)) - mixedDensity S K R i L (u j)| ≤
      2 * L := by
  have hp := primeProduct_pos h
  have hm := fiberMass_pos K R i
  have hc : 0 ≤ L / (fiberMass K R i * primeProduct S) := by positivity
  have hv : Monotone (fun j => L * u j) := fun _ _ hj => mul_le_mul_of_nonneg_left (hu hj) hL.le
  simp only [mixedDensity, ← mul_sub, abs_mul, abs_of_nonneg hc, ← mul_sum]
  refine (mul_le_mul_of_nonneg_left (mixedProfile_variation K R i h hv n) hc).trans_eq ?_
  field_simp

theorem mixedDensity_eVariationOn (h : ∀ p ∈ S, Nat.Prime p) {L : ℝ} (hL : 0 < L) :
    eVariationOn (mixedDensity S K R i L) Set.univ ≤ ENNReal.ofReal (2 * L) := by
  apply iSup_le
  rintro ⟨n, u, hu, _⟩
  simp only [edist_dist, Real.dist_eq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mixedDensity_variation K R i h hL hu n)

end

end Erdos490

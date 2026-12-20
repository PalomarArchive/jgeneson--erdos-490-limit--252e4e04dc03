module

public import Erdos490.FourierPoisson

/-!
# Stability of a sum of Poisson jumps

If two finite intensities of nonnegative jumps differ by at most Δ on each
strict upper tail, the laws of their sums differ by at most Δ on each closed
lower tail. Adding jumps of size zero makes the intensities have equal mass.
We then compare the convolution powers one jump at a time.
-/

@[expose] public section

namespace Erdos490
open MeasureTheory Real Set Filter
open scoped ENNReal Nat
noncomputable section

private lemma conv_real_Iic (ρ μ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    (t : ℝ) : (ρ ∗ μ).real (Iic t) = ∫ x, μ.real (Iic (t - x)) ∂ρ := by
  have hi : Integrable ((Iic t).indicator (1 : ℝ → ℝ)) (ρ ∗ μ) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  rw [← integral_indicator_one measurableSet_Iic, integral_conv hi]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [← integral_indicator_one (μ := μ) measurableSet_Iic]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  simp only [indicator, mem_Iic, Pi.one_apply, le_sub_iff_add_le, add_comm x y]

private lemma integrable_real_Iic (ρ μ : Measure ℝ) [IsFiniteMeasure ρ] [IsFiniteMeasure μ]
    (t : ℝ) : Integrable (fun x ↦ μ.real (Iic (t - x))) ρ := by
  have hm : Antitone (fun x ↦ μ.real (Iic (t - x))) :=
    fun _ _ hx ↦ measureReal_mono (Iic_subset_Iic.mpr (sub_le_sub_left hx _))
  apply Integrable.of_bound hm.measurable.aestronglyMeasurable (μ.real univ)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

private lemma conv_real_Iic_sub_le (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    {μ η : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure η] {D : ℝ}
    (h : ∀ t, |μ.real (Iic t) - η.real (Iic t)| ≤ D) (t : ℝ) :
    |(ρ ∗ μ).real (Iic t) - (ρ ∗ η).real (Iic t)| ≤ D * ρ.real univ := by
  rw [conv_real_Iic, conv_real_Iic, ← integral_sub (integrable_real_Iic ρ μ t)
    (integrable_real_Iic ρ η t), ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le_const
  filter_upwards with x
  exact (Real.norm_eq_abs _).trans_le (h (t - x))

private lemma jumpPower_real_Iic_sub_le {μ η : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure η] (hm : μ.real univ = η.real univ) {D : ℝ}
    (h : ∀ t, |μ.real (Iic t) - η.real (Iic t)| ≤ D) (n : ℕ) (t : ℝ) :
    |(jumpPower μ (n + 1)).real (Iic t) - (jumpPower η (n + 1)).real (Iic t)| ≤
      (n + 1 : ℝ) * D * μ.real univ ^ n := by
  induction n generalizing t with
  | zero => simpa [jumpPower] using h t
  | succ n ih =>
    change |(μ ∗ jumpPower μ (n + 1)).real (Iic t) -
      (η ∗ jumpPower η (n + 1)).real (Iic t)| ≤ _
    apply (abs_sub_le _ ((μ ∗ jumpPower η (n + 1)).real (Iic t)) _).trans
    have hv := conv_real_Iic_sub_le (jumpPower η (n + 1)) h t
    rw [Measure.conv_comm _ μ, Measure.conv_comm _ η] at hv
    refine (add_le_add (conv_real_Iic_sub_le μ ih t) hv).trans_eq ?_
    have ha : (jumpPower η (n + 1)).real univ = μ.real univ ^ (n + 1) := by
      rw [hm, measureReal_def, measureReal_def, jumpPower_mass, ENNReal.toReal_pow]
    rw [ha, Nat.cast_succ, pow_succ]
    ring

private lemma jumpLaw_real_Iic_hasSum (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    HasSum (fun n : ℕ ↦ exp (-μ.real univ) / n ! * (jumpPower μ n).real (Iic t))
      ((jumpLaw μ).real (Iic t)) := by
  have hi : Integrable ((Iic t).indicator (1 : ℝ → ℝ)) (jumpLaw μ) :=
    (integrable_const (1 : ℝ)).indicator measurableSet_Iic
  unfold jumpLaw at hi
  have hp (n : ℕ) := ENNReal.toReal_ofReal (by positivity : 0 ≤ exp (-(μ univ).toReal) / n !)
  simpa only [integral_indicator_one measurableSet_Iic, measureReal_def, Measure.smul_apply,
    smul_eq_mul, ENNReal.toReal_mul, hp, jumpLaw] using hasSum_integral_measure hi

private lemma jumpLaw_real_Iic_sub_le_of_mass {μ η : Measure ℝ} [IsFiniteMeasure μ]
    [IsFiniteMeasure η] (hm : μ.real univ = η.real univ) {D : ℝ}
    (h : ∀ t, |μ.real (Iic t) - η.real (Iic t)| ≤ D) (t : ℝ) :
    |(jumpLaw μ).real (Iic t) - (jumpLaw η).real (Iic t)| ≤ D := by
  have hs := (hasSum_nat_add_iff' 1).mpr
    ((jumpLaw_real_Iic_hasSum μ t).sub (jumpLaw_real_Iic_hasSum η t))
  have hz : jumpPower μ 0 = jumpPower η 0 := rfl
  simp only [Finset.sum_range_one, ← hm, hz, sub_self, sub_zero] at hs
  have hP := ProbabilityTheory.hasSum_one_poissonMeasure (μ univ).toNNReal
  change HasSum (fun n : ℕ ↦ exp (-μ.real univ) * μ.real univ ^ n / n !) 1 at hP
  rw [← Real.norm_eq_abs]
  refine (hs.norm_le_of_bounded (hP.mul_right D) ?_).trans_eq (one_mul _)
  intro n
  rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (jumpPower_real_Iic_sub_le hm h n t)
    (by positivity)).trans_eq ?_
  rw [Nat.factorial_succ]
  push_cast
  field_simp


private def pad (μ η : Measure ℝ) : Measure ℝ :=
  μ + ENNReal.ofReal (η.real univ) • Measure.dirac 0

private instance pad_finite (μ η : Measure ℝ) [IsFiniteMeasure μ] :
    IsFiniteMeasure (pad μ η) := by
  have : IsFiniteMeasure (ENNReal.ofReal (η.real univ) • Measure.dirac (0 : ℝ)) := by
    constructor
    simp
  unfold pad
  infer_instance

private lemma pad_mass (μ η : Measure ℝ) [IsFiniteMeasure μ] :
    (pad μ η).real univ = μ.real univ + η.real univ := by
  simp [pad, measureReal_def, ENNReal.toReal_add (measure_ne_top μ univ)
    ENNReal.ofReal_ne_top]

private lemma jumpLaw_pad (μ η : Measure ℝ) [IsFiniteMeasure μ] :
    jumpLaw (pad μ η) = jumpLaw μ := by
  let ν := ENNReal.ofReal (η.real univ) • Measure.dirac (0 : ℝ)
  have : IsFiniteMeasure ν := by constructor; simp [ν]
  have hν : jumpLaw ν = Measure.dirac 0 := by
    apply Measure.ext_of_charFun
    funext w
    rw [jumpLaw_charFun, charFun_apply_real, charFun_apply_real]
    simp [ν, integral_smul_measure, measureReal_def]
  change jumpLaw (μ + ν) = _
  rw [jumpLaw_add, hν]
  simp

private lemma pad_real_Iic (μ η : Measure ℝ) [IsFiniteMeasure μ]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (t : ℝ) :
    (pad μ η).real (Iic t) =
      if 0 ≤ t then (pad μ η).real univ - μ.real (Ioi t) else 0 := by
  split_ifs with ht
  · rw [← compl_Ioi, measureReal_compl measurableSet_Ioi]
    have h0 : (0 : ℝ) ∉ Ioi t := not_lt.mpr ht
    simp [pad, measureReal_def, Measure.dirac_apply' _ measurableSet_Ioi, h0]
  · have h0 : (0 : ℝ) ∉ Iic t := ht
    have h : μ (Iic t) = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (hμ.mono fun _ hx hy ↦ ht (hx.trans hy))
    simp [pad, measureReal_def, h, Measure.dirac_apply' _ measurableSet_Iic, h0]

/-- The Kolmogorov discrepancy of the sums is at most the tail discrepancy
of their intensities. The intensities may have different masses. -/
theorem jumpLaw_cdf_le {ν τ : Measure ℝ} [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hτ : ∀ᵐ x ∂τ, 0 ≤ x) {Δ : ℝ}
    (hΔ : ∀ v : ℝ, 0 ≤ v → |ν.real (Ioi v) - τ.real (Ioi v)| ≤ Δ) (t : ℝ) :
    |(jumpLaw ν).real (Iic t) - (jumpLaw τ).real (Iic t)| ≤ Δ := by
  have hm : (pad ν τ).real univ = (pad τ ν).real univ := by
    rw [pad_mass, pad_mass, add_comm]
  rw [← jumpLaw_pad ν τ, ← jumpLaw_pad τ ν]
  apply jumpLaw_real_Iic_sub_le_of_mass hm _ t
  intro v
  rw [pad_real_Iic _ _ hν, pad_real_Iic _ _ hτ, hm]
  split_ifs with hv
  · rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hΔ v hv
  · rw [sub_self, abs_zero]
    exact (abs_nonneg _).trans (hΔ 0 le_rfl)

end
end Erdos490

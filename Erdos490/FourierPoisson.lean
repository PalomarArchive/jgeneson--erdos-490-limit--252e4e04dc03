module

public import Mathlib

/-!
# Finite sums of Poisson jumps

For a finite measure λ the sum has distribution
`exp (-λ univ) * ∑ λ^{*n} / n !`. This includes the atom at zero.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set
open scoped ENNReal Nat

namespace Erdos490

/-- Unnormalized convolution powers, starting with unit mass at zero. -/
def jumpPower (ν : Measure ℝ) : ℕ → Measure ℝ
  | 0 => Measure.dirac 0
  | n+1 => ν ∗ jumpPower ν n

instance jumpPower_finite (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    IsFiniteMeasure (jumpPower ν n) := by
  induction n with
  | zero => rw [jumpPower]; infer_instance
  | succ n ih => rw [jumpPower]; infer_instance

theorem jumpPower_mass (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) :
    jumpPower ν n univ = (ν univ)^n := by
  induction n with
  | zero => simp [jumpPower]
  | succ n ih =>
    rw [jumpPower, Measure.conv, Measure.map_apply (by fun_prop) MeasurableSet.univ]
    rw [preimage_univ, ← univ_prod_univ, Measure.prod_prod, ih, pow_succ']

theorem jumpPower_charFun (ν : Measure ℝ) [IsFiniteMeasure ν] (n : ℕ) (w : ℝ) :
    charFun (jumpPower ν n) w = (charFun ν w)^n := by
  induction n with
  | zero => simp [jumpPower]
  | succ n ih => rw [jumpPower, charFun_conv, ih, pow_succ']

/-- Distribution of a sum of jumps with finite intensity `ν`. -/
def jumpLaw (ν : Measure ℝ) : Measure ℝ :=
  Measure.sum fun n : ℕ ↦ ENNReal.ofReal (exp (-ν.real univ) / n !) • jumpPower ν n

instance jumpLaw_probability (ν : Measure ℝ) [IsFiniteMeasure ν] :
    IsProbabilityMeasure (jumpLaw ν) := by
  constructor
  rw [jumpLaw, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, jumpPower_mass, smul_eq_mul]
  have hm : ENNReal.ofReal (ν.real univ) = ν univ :=
    ENNReal.ofReal_toReal (measure_ne_top _ _)
  have h := ProbabilityTheory.hasSum_one_poissonMeasure (ν univ).toNNReal
  change HasSum (fun n : ℕ ↦ exp (-ν.real univ) * ν.real univ ^ n / n !) 1 at h
  have he : ∀ n : ℕ, ENNReal.ofReal (exp (-ν.real univ) / n !) * (ν univ)^n =
      ENNReal.ofReal (exp (-ν.real univ) * ν.real univ ^ n / n !) := by
    intro n
    rw [mul_div_right_comm, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_pow (by positivity), hm]
  simp_rw [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h.summable, h.tsum_eq,
    ENNReal.ofReal_one]

theorem jumpLaw_charFun (ν : Measure ℝ) [IsFiniteMeasure ν] (w : ℝ) :
    charFun (jumpLaw ν) w = Complex.exp (charFun ν w - ν.real univ) := by
  have hi : Integrable (fun x : ℝ ↦ Complex.exp (w * x * Complex.I)) (jumpLaw ν) :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp [← Complex.ofReal_mul])
  unfold jumpLaw at hi
  rw [charFun_apply_real, jumpLaw, integral_sum_measure hi]
  have hp (n : ℕ) := ENNReal.toReal_ofReal (by positivity :
    0 ≤ exp (-ν.real univ) / n !)
  simp_rw [integral_smul_measure, hp, ← charFun_apply_real, jumpPower_charFun]
  rw [sub_eq_neg_add, Complex.exp_add, Complex.exp_eq_exp_ℂ,
      ← (NormedSpace.expSeries_div_hasSum_exp (charFun ν w)).tsum_eq, ← tsum_mul_left]
  congr with n
  rw [← Complex.exp_eq_exp_ℂ, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_exp]
  push_cast
  ring

theorem jumpLaw_add (ν τ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure τ] :
    jumpLaw (ν + τ) = jumpLaw ν ∗ jumpLaw τ := by
  apply Measure.ext_of_charFun
  funext w
  have hi (μ : Measure ℝ) [IsFiniteMeasure μ] :
      Integrable (fun x : ℝ ↦ Complex.exp (w * x * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp [← Complex.ofReal_mul])
  have hadd : charFun (ν + τ) w = charFun ν w + charFun τ w := by
    simp only [charFun_apply_real, integral_add_measure (hi ν) (hi τ)]
  rw [charFun_conv, jumpLaw_charFun, jumpLaw_charFun, jumpLaw_charFun, hadd,
    measureReal_add_apply, Complex.ofReal_add, ← Complex.exp_add]
  congr 1
  ring

private lemma jumpPower_nn {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ᵐ u ∂ν, 0 ≤ u)
    (n : ℕ) : ∀ᵐ x ∂jumpPower ν n, 0 ≤ x := by
  induction n with
  | zero => simp [jumpPower]
  | succ n ih =>
    rw [jumpPower, Measure.conv, ae_map_iff (by fun_prop) (by measurability),
      Measure.ae_prod_iff_ae_ae (by measurability)]
    filter_upwards [hν] with u hu
    filter_upwards [ih] with x hx
    exact add_nonneg hu hx

/-- The measure obtained by weighting each point by its nonnegative part. -/
abbrev weighted (μ : Measure ℝ) := μ.withDensity ENNReal.ofReal

private lemma weighted_conv {μ ν : Measure ℝ} [SFinite μ] [SFinite ν]
    (hμ : ∀ᵐ x ∂μ, 0 ≤ x) (hν : ∀ᵐ y ∂ν, 0 ≤ y) :
    weighted (μ ∗ ν) = (weighted μ) ∗ ν + μ ∗ (weighted ν) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf,
    Measure.lintegral_conv (by fun_prop), lintegral_add_measure,
    Measure.lintegral_conv hf, Measure.lintegral_conv hf,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop)
      (Measurable.lintegral_prod_right (by unfold Function.uncurry; fun_prop))]
  rw [← lintegral_add_left (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [hμ] with x hx
  simp only [Pi.mul_apply]
  rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop), ← lintegral_add_left (by fun_prop)]
  apply lintegral_congr_ae
  filter_upwards [hν] with y hy
  simp only [Pi.mul_apply, ENNReal.ofReal_add hx hy, add_mul]

private lemma weighted_power {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hν : ∀ᵐ u ∂ν, 0 ≤ u) (n : ℕ) :
    weighted (jumpPower ν (n+1)) = ((n:ℝ≥0∞) + 1) • (jumpPower ν n ∗ weighted ν) := by
  induction n with
  | zero => simp [jumpPower]
  | succ n ih =>
    have he : jumpPower ν (n+1) = ν ∗ jumpPower ν n := rfl
    rw [jumpPower, weighted_conv hν (jumpPower_nn hν _), ih,
      Measure.conv_smul_right, ← Measure.conv_assoc ν (jumpPower ν n),
      ← he, Measure.conv_comm (weighted ν), Nat.cast_succ,
      add_comm, add_smul ((n:ℝ≥0∞)+1), one_smul]

private theorem sum_conv (m : ℕ → Measure ℝ) (ν : Measure ℝ) [SFinite ν] :
    Measure.sum m ∗ ν = Measure.sum (fun i ↦ m i ∗ ν) := by
  simp only [Measure.conv, Measure.prod_sum_left]
  exact Measure.map_sum (by fun_prop)

private theorem shifted_factorial (m : ℝ) (n : ℕ) :
    ENNReal.ofReal (exp (-m) / (n+1)!) * ((n : ℝ≥0∞) + 1) =
      ENNReal.ofReal (exp (-m) / n !) := by
  have h : ((n : ℝ≥0∞) + 1) = ENNReal.ofReal ((n:ℝ) + 1) := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  rw [h, ← ENNReal.ofReal_mul (by positivity), Nat.factorial_succ]
  push_cast
  congr 1
  field_simp


private theorem split_sum (a : ℕ → ℝ≥0∞) :
    ∑' i, a i = a 0 + ∑' i, a (i+1) :=
  tsum_eq_zero_add' (ENNReal.summable (f := fun i ↦ a (i+1)))

theorem sum_first (m : ℕ → Measure ℝ) :
    Measure.sum m = m 0 + Measure.sum (fun n ↦ m (n+1)) := by
  apply Measure.ext
  intro s hs
  rw [Measure.sum_apply _ hs, Measure.add_apply, Measure.sum_apply _ hs]
  exact split_sum (fun i ↦ m i s)

/-- The finite-jump Mecke equation, written as an identity of measures.
Weighting a point by the sum is equivalent to marking one of the jumps. -/
theorem weighted_jumpLaw {ν : Measure ℝ} [IsFiniteMeasure ν] (hν : ∀ᵐ u ∂ν, 0 ≤ u) :
    weighted (jumpLaw ν) = jumpLaw ν ∗ weighted ν := by
  unfold jumpLaw weighted
  rw [withDensity_sum, sum_conv, sum_first]
  have he : (jumpPower ν 0).withDensity ENNReal.ofReal = 0 := by
    simp [jumpPower, dirac_withDensity]
  rw [withDensity_smul_measure, he, smul_zero, zero_add]
  congr 1
  funext n
  have hp := weighted_power hν n
  unfold weighted at hp
  rw [withDensity_smul_measure, Measure.conv_smul_left, hp,
    smul_smul, shifted_factorial]

private theorem jumpPower_gt {ν : Measure ℝ} [IsFiniteMeasure ν] {a : ℝ}
    (ha : 0 ≤ a) (hν : ∀ᵐ u ∂ν, a < u) (n : ℕ) :
    ∀ᵐ x ∂jumpPower ν (n+1), a < x := by
  rw [jumpPower, Measure.conv, ae_map_iff (by fun_prop) (by measurability),
    Measure.ae_prod_iff_ae_ae (by measurability)]
  filter_upwards [hν] with u hu
  filter_upwards [jumpPower_nn (hν.mono (fun _ h ↦ ha.trans h.le)) n] with x hx
  exact lt_add_of_lt_of_nonneg hu hx

/-- Separate the event of no jumps. -/
theorem jumpLaw_separate {ν : Measure ℝ} [IsFiniteMeasure ν] {a : ℝ}
    (ha : 0 ≤ a) (hν : ∀ᵐ u ∂ν, a < u) :
    jumpLaw ν = ENNReal.ofReal (exp (-ν.real univ)) • Measure.dirac 0 +
      (jumpLaw ν).restrict (Ioi a) := by
  unfold jumpLaw
  rw [sum_first, Measure.restrict_add, Measure.restrict_smul, jumpPower, restrict_dirac,
    ite_eq_right (show (0:ℝ) ∉ Ioi a from not_lt.mpr ha), smul_zero, zero_add,
    Measure.restrict_sum _ measurableSet_Ioi]
  simp only [Nat.factorial_zero, Nat.cast_one, div_one]
  congr 2
  funext n
  rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem (s := Ioi a) (jumpPower_gt ha hν n)]

end Erdos490

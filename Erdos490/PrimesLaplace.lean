module

public import Erdos490.Primes

/-!
# Laplace transform of the centered von Mangoldt sum

Removing the pole of the logarithmic derivative first determines the
centering constant and then gives a continuous boundary value on the
imaginary axis.
-/

@[expose] public section

namespace Erdos490.Primes

open Finset Filter MeasureTheory
open ArithmeticFunction.vonMangoldt
open DirichletCharacter (LFunctionTrivChar₁ differentiable_LFunctionTrivChar₁ LFunctionTrivChar₁_apply_one_ne_zero)
open scoped Topology

noncomputable section

def regular (s : ℂ) := LFunctionResidueClassAux (1 : ZMod 1) s

private theorem regular_continuous : ContinuousOn regular {s : ℂ | 1 ≤ s.re} :=
  continuousOn_LFunctionResidueClassAux _

private theorem regular_diff : DifferentiableAt ℂ regular 1 := by
  classical
  have hd := differentiable_LFunctionTrivChar₁ 1
  have hr : regular = (fun s => -deriv (LFunctionTrivChar₁ 1) s / LFunctionTrivChar₁ 1 s) := by
    funext s
    simp [regular, LFunctionResidueClassAux, Subsingleton.elim (1 : DirichletCharacter ℂ 1) default]
  rw [hr]
  exact ((hd.deriv 1).neg).div (hd 1) (LFunctionTrivChar₁_apply_one_ne_zero 1)

theorem regular_real : regular 1 = ↑(regular 1).re := by
  have ht : Tendsto (fun x : ℝ => regular x) (𝓝[>] 1) (𝓝 (regular 1)) := by
    have hm : Set.MapsTo (fun x : ℝ => (x : ℂ)) (Set.Ioi 1) {s : ℂ | 1 ≤ s.re} :=
      fun _ hx => le_of_lt hx
    simpa [Function.comp_def] using (regular_continuous 1 (by simp)).tendsto.comp
      (Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin hm)
  apply tendsto_nhds_unique ht
  apply (Complex.continuous_ofReal.continuousAt.tendsto.comp
    (Complex.continuous_re.continuousAt.tendsto.comp ht)).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact (LFunctionResidueClassAux_real (isUnit_one (M := ZMod 1)) hx).symm

def boundary (z : ℂ) := dslope regular 1 (1 + z)

theorem boundary_continuous : ContinuousOn boundary {z : ℂ | 0 ≤ z.re} := by
  have hc : ContinuousOn (dslope regular 1) {s : ℂ | 1 ≤ s.re} := by
    intro s hs
    rcases eq_or_ne s 1 with rfl | h
    · exact (continuousAt_dslope_same.mpr regular_diff).continuousWithinAt
    · exact (continuousWithinAt_dslope_of_ne h).mpr (regular_continuous s hs)
  exact hc.comp (continuous_const.add continuous_id).continuousOn
    (fun z hz => by simpa using hz)

private theorem regular_eq {z : ℂ} (hz : 0 < z.re) :
    regular (1 + z) = LSeries (fun n => (Λ n : ℂ)) (1 + z) - 1 / z := by
  have he : residueClass (1 : ZMod 1) = (Λ ·) := by
    funext n
    simp [residueClass, Set.indicator, Subsingleton.elim (n : ZMod 1) 1]
  have hs : 1 < (1 + z).re := by simpa using hz
  simpa [regular, he] using eqOn_LFunctionResidueClassAux
    (isUnit_one (M := ZMod 1)) (show (1 + z) ∈ {s : ℂ | 1 < s.re} from hs)

theorem boundary_eq {z : ℂ} (hz : 0 < z.re) :
    boundary z = (LSeries (fun n => (Λ n : ℂ)) (1 + z) - 1 / z - regular 1) / z := by
  have hn : (1 + z : ℂ) ≠ 1 := by
    intro h
    have : z = 0 := by simpa using h
    simp [this] at hz
  rw [boundary, dslope_of_ne _ hn, slope_def_field, regular_eq hz, add_sub_cancel_left]



private theorem t_integrable {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (t : ℂ) * Complex.exp (-z*t)) (Set.Ioi 0) := by
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) hz
  simp only [Real.rpow_one] at hi
  apply hi.mono' (Continuous.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  simp [Complex.norm_exp, abs_of_pos (Set.mem_Ioi.mp ht)]

private theorem t_integral {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi 0, (t : ℂ) * Complex.exp (-z*t)) = 1 / z / z := by
  have hd : ∀ t : ℝ, HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := fun t => by
    simpa using (hasDerivAt_id' t).ofReal_comp
  have hv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Complex.exp (-z*x))
      (Complex.exp (-z*t) * -z) t := fun t => by
    simpa using ((hd t).const_mul (-z)).cexp
  have hneg : (-z).re < 0 := by simp [hz]
  have hlim : Tendsto (fun t : ℝ => (t : ℂ) * Complex.exp (-z*t)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 _ hz).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp [Complex.norm_exp, abs_of_pos ht]
  have hzero : Tendsto (fun t : ℝ => (t : ℂ) * Complex.exp (-z*t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun t : ℝ => (t : ℂ) * Complex.exp (-z*t)) by
      fun_prop).continuousWithinAt (x := 0) (s := Set.Ioi 0)
  have h := integral_Ioi_mul_deriv_eq_deriv_mul (a := 0) (u' := fun _ => (1 : ℂ))
    (v' := fun t => Complex.exp (-z*t)* -z) (fun t _ => hd t) (fun t _ => hv t)
    (by simpa [IntegrableOn, Pi.mul_def, mul_assoc] using (t_integrable hz).mul_const (-z))
    (by simpa [Pi.mul_def] using integrableOn_exp_mul_complex_Ioi hneg 0) hzero hlim
  simp only [← mul_assoc, integral_mul_const, one_mul, integral_exp_mul_complex_Ioi hneg,
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq, sub_zero, zero_sub] at h
  exact (eq_div_iff (show z ≠ 0 from fun h => by simp [h] at hz)).mpr
    (by simpa using h)

private def summand (z : ℂ) (n : ℕ) : ℝ → ℂ :=
  (Set.Ici (Real.log n)).indicator fun t => (Λ n / (n : ℝ) : ℝ) * Complex.exp (-z*t)

private theorem summand_int {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    Integrable (summand z n) := by
  rw [summand, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_mul_complex_Ioi (a := -z) (by simp [hz]) _).const_mul _

private theorem summand_integral {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    (∫ t, summand z n t) = LSeries.term (fun k => (Λ k : ℂ)) (1+z) n / z := by
  rw [summand, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi,
    integral_const_mul, integral_exp_mul_complex_Ioi (a := -z) (by simp [hz])]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [LSeries.term_of_ne_zero hn, Complex.cpow_add _ _ hn', Complex.cpow_one,
    Complex.cpow_def_of_ne_zero hn', Complex.ofReal_log (by positivity),
    neg_mul, mul_comm z, Complex.exp_neg, Complex.ofReal_div, Complex.ofReal_natCast]
  ring

private theorem summand_norm {z : ℂ} (hz : 0 < z.re) (n : ℕ) :
    (∫ t, ‖summand z n t‖) = ‖LSeries.term (fun k => (Λ k : ℂ)) (1+z) n‖ / z.re := by
  simp only [summand, norm_indicator_eq_indicator_norm]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  simp only [norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  rw [integral_const_mul, integral_exp_mul_Ioi (a := -z.re) (by simp [hz]), LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn]
  have h : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hΛ : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
  simp only [hn, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hΛ,
    abs_of_nonneg (div_nonneg hΛ h.le), Complex.add_re, Complex.one_re]
  rw [Real.rpow_add h, Real.rpow_one, Real.rpow_def_of_pos h, neg_mul, mul_comm z.re, Real.exp_neg]
  ring

def mangoldtSum (x : ℝ) : ℝ :=
  ∑ d ∈ Ioc 0 ⌊Real.exp x⌋₊, Λ d / (d : ℝ)

theorem mangoldtSum_mono : Monotone mangoldtSum := by
  intro x y h
  apply sum_le_sum_of_subset_of_nonneg
  · exact Ioc_subset_Ioc le_rfl (Nat.floor_mono (Real.exp_le_exp.mpr h))
  · exact fun d _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg d.cast_nonneg

private theorem summand_sum (z : ℂ) (x : ℝ) :
    ∑' n, summand z n x = (mangoldtSum x : ℂ) * Complex.exp (-z*x) := by
  have hi (n : ℕ) (hn : 0 < n) :
      x ∈ Set.Ici (Real.log (n:ℝ)) ↔ n ≤ ⌊Real.exp x⌋₊ := by
    rw [Set.mem_Ici, Real.log_le_iff_le_exp (by exact_mod_cast hn),
      Nat.le_floor_iff' hn.ne']
  rw [mangoldtSum, Complex.ofReal_sum, sum_mul, tsum_eq_sum (s := Ioc 0 ⌊Real.exp x⌋₊)]
  · refine sum_congr rfl fun n hn => ?_
    rw [summand, Set.indicator_of_mem ((hi n (mem_Ioc.mp hn).1).mpr (mem_Ioc.mp hn).2)]
  · intro n hn
    by_cases h : n = 0
    · simp [summand, h]
    · rw [summand, Set.indicator_of_notMem]
      intro hx
      exact hn (mem_Ioc.mpr ⟨Nat.pos_of_ne_zero h,(hi n (Nat.pos_of_ne_zero h)).mp hx⟩)

private theorem mangoldt_integral {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ, (mangoldtSum t : ℂ) * Complex.exp (-z*t)) =
      LSeries (fun k => (Λ k : ℂ)) (1+z) / z := by
  have hs : Summable (fun n => ∫ t, ‖summand z n t‖) := by
    simp_rw [summand_norm hz]
    exact (ArithmeticFunction.LSeriesSummable_vonMangoldt
      (show 1 < (1 + z).re by simpa using hz)).norm.div_const _
  simp_rw [← summand_sum, ← integral_tsum_of_summable_integral_norm (summand_int hz) hs,
    summand_integral hz, tsum_div_const]
  rfl

theorem floor_log_error {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ x - Real.log ⌊Real.exp x⌋₊ ∧
    x - Real.log ⌊Real.exp x⌋₊ ≤ (⌊Real.exp x⌋₊ : ℝ)⁻¹ := by
  have h : 0 < (⌊Real.exp x⌋₊ : ℝ) := by
    exact_mod_cast Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr hx)
  constructor
  · exact sub_nonneg.mpr ((Real.log_le_iff_le_exp h).mpr (Nat.floor_le (Real.exp_pos x).le))
  have he := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos x) h)
  rw [Real.log_div (Real.exp_pos x).ne' h.ne', Real.log_exp] at he
  refine he.trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ h, add_mul, inv_mul_cancel₀ h.ne', one_mul, add_comm]
  exact (Nat.lt_floor_add_one _).le

def centered (x : ℝ) : ℝ :=
  (Set.Ici 0).indicator (fun t => mangoldtSum t - t - (regular 1).re) x

theorem centered_measurable : Measurable centered :=
  ((mangoldtSum_mono.measurable.sub measurable_id).sub measurable_const).indicator measurableSet_Ici

theorem centered_neg (x : ℝ) (hx : x < 0) : centered x = 0 :=
  Set.indicator_of_notMem (Set.notMem_Ici.mpr hx) _

theorem centered_nonneg (x : ℝ) (hx : 0 ≤ x) :
    centered x = mangoldtSum x - x - (regular 1).re :=
  Set.indicator_of_mem (Set.mem_Ici.mpr hx) _

theorem centered_slow (x y : ℝ) (hx : 0 ≤ x) (hy : x ≤ y) :
    centered x - (y - x) ≤ centered y := by
  rw [centered_nonneg x hx, centered_nonneg y (hx.trans hy)]
  linarith [mangoldtSum_mono hy]

theorem centered_bounded (x : ℝ) :
    |centered x| ≤ Real.log 4 + 5 + |(regular 1).re| := by
  rcases le_or_gt 0 x with hx|hx
  · have hn := Nat.floor_pos.mpr (Real.one_le_exp_iff.mpr hx)
    have h₁ : (⌊Real.exp x⌋₊ : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast hn)
    have hb := first_mertens hn
    have h₂ := floor_log_error hx
    rw [centered_nonneg x hx]
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [mangoldtSum, abs_le]
    constructor <;> linarith [abs_le.mp hb]
  · rw [centered_neg x hx, abs_zero]
    positivity

private theorem mangoldt_Ioi {z : ℂ} (hz : 0 < z.re) :
    (∫ t : ℝ in Set.Ioi 0, (mangoldtSum t : ℂ) * Complex.exp (-z*t)) =
      LSeries (fun k => (Λ k : ℂ)) (1+z) / z := by
  rw [← mangoldt_integral hz, ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  rcases le_or_gt 0 t with ht|ht
  · exact Set.indicator_of_mem (Set.mem_Ici.mpr ht) _
  · have hf : ⌊Real.exp t⌋₊ = 0 := Nat.floor_eq_zero.mpr (Real.exp_lt_one_iff.mpr ht)
    rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr ht)]
    simp [mangoldtSum, hf]

private theorem centered_integrable {z : ℂ} (hz : 0 < z.re) :
    IntegrableOn (fun t : ℝ => (centered t : ℂ) * Complex.exp (-z*t)) (Set.Ioi 0) := by
  have h := integrableOn_exp_mul_complex_Ioi (a := -z) (by simp [hz]) 0
  apply (h.norm.const_mul (Real.log 4 + 5 + |(regular 1).re|)).mono'
  · exact ((Complex.measurable_ofReal.comp centered_measurable).mul
      (show Measurable (fun t : ℝ => Complex.exp (-z*t)) by fun_prop)).aestronglyMeasurable
  · filter_upwards with t
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (centered_bounded t) (norm_nonneg _)

theorem centered_transform (z : ℂ) (hz : 0 < z.re) :
    (∫ t : ℝ, (centered t : ℂ) * Complex.exp (-z*t)) = boundary z := by
  have he : (∫ t : ℝ, (centered t : ℂ) * Complex.exp (-z*t)) =
      ∫ t : ℝ in Set.Ioi 0, (centered t : ℂ) * Complex.exp (-z*t) := by
    rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    rcases le_or_gt 0 t with ht|ht
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr ht)]
    · rw [Set.indicator_of_notMem (Set.notMem_Ici.mpr ht)]
      simp [centered_neg t ht]
  have hneg : (-z).re < 0 := by simp [hz]
  have hi := (integrableOn_exp_mul_complex_Ioi hneg 0).const_mul (regular 1)
  have hs := centered_integrable hz
  have hs' := t_integrable hz
  have hm := mangoldt_Ioi hz
  have he' :
      (∫ t : ℝ in Set.Ioi 0, (centered t : ℂ) * Complex.exp (-z*t)) +
      (∫ t : ℝ in Set.Ioi 0, (t : ℂ) * Complex.exp (-z*t)) +
      (∫ t : ℝ in Set.Ioi 0, regular 1 * Complex.exp (-z*t)) =
      LSeries (fun k => (Λ k : ℂ)) (1+z) / z := by
    erw [← integral_add hs hs', ← integral_add (hs.add hs') hi, ← hm]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    simp only [Pi.add_apply]
    rw [centered_nonneg _ (Set.mem_Ioi.mp ht).le, Complex.ofReal_sub, Complex.ofReal_sub,
      ← regular_real]
    ring
  rw [t_integral hz, integral_const_mul, integral_exp_mul_complex_Ioi hneg] at he'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div_neg_eq] at he'
  rw [he, boundary_eq hz]
  linear_combination he'

theorem weightedError_limit_of_centered (h : Tendsto centered atTop (𝓝 0)) :
    ∃ z, Tendsto weightedError atTop (𝓝 z) := by
  apply weightedError_limit_of_mangoldt (l := (regular 1).re)
  have ht := h.comp (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine (show Tendsto (fun n : ℕ => centered (Real.log n) + (regular 1).re) atTop
    (𝓝 (regular 1).re) by simpa [Function.comp_def] using ht.add_const (regular 1).re).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have h₁ : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [centered_nonneg _ (Real.log_nonneg h₁), mangoldtSum, Real.exp_log (by linarith),
    Nat.floor_natCast, sub_add_cancel]

end
end Erdos490.Primes

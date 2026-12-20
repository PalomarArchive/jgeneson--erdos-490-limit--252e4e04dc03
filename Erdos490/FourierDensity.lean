module

public import Erdos490.FourierPoisson

/-!
# The intensity measure and the completion probability

Use the intensity `b u / u` on `(a,d]`, where the color function `b` takes
values in `[0,1]`. The weighted jump identity cancels the denominator.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace Erdos490

/-- A measurable coloring with finite intensity. -/
structure Color where
  b : ℝ → ℝ
  meas : Measurable b
  bounds : ∀ u, b u ∈ Icc (0 : ℝ) 1
  off : ∀ u ∉ Ioc (0 : ℝ) 1, b u = 0
  finite : Integrable (fun u ↦ b u / u)

namespace Color

/-- Indicator of any measurable subset of `(a,1]` with positive cutoff. -/
def ofSet (E : Set ℝ) (hm : MeasurableSet E) {a : ℝ} (ha : 0 < a) (hE : E ⊆ Ioc a 1) :
    Color where
  b := E.indicator (fun _ ↦ (1:ℝ))
  meas := measurable_const.indicator hm
  bounds := by
    intro u
    by_cases hu : u ∈ E <;> simp [hu]
  off := by
    intro u hu
    exact indicator_of_notMem (fun h ↦ hu ⟨ha.trans (hE h).1, (hE h).2⟩) _
  finite := by
    have h : Integrable ((Ioc a 1).indicator (fun _ ↦ 1/a)) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
    apply h.mono' (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards with u
    by_cases hu : u ∈ E
    · have hu' := hE hu
      rw [indicator_of_mem hu, indicator_of_mem hu', Real.norm_eq_abs,
        abs_of_nonneg (one_div_pos.mpr (ha.trans hu'.1)).le]
      exact one_div_le_one_div_of_le ha hu'.1.le
    · rw [indicator_of_notMem hu, zero_div, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ (one_div_pos.mpr ha).le) u

variable (c : Color)

@[fun_prop] lemma measurable_b : Measurable c.b := c.meas

theorem abs_le_one (u : ℝ) : |c.b u| ≤ 1 := by
  rw [abs_of_nonneg (c.bounds _).1]
  exact (c.bounds _).2

private lemma b_le : ∀ u, |c.b u| ≤ (Ioc (0:ℝ) 1).indicator (fun _ ↦ (1:ℝ)) u := by
  intro u
  by_cases h : u ∈ Ioc (0:ℝ) 1
  · simpa only [indicator_of_mem h] using c.abs_le_one u
  · simp [c.off u h, h]

theorem integrable : Integrable c.b :=
  ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (show volume (Ioc (0:ℝ) 1) ≠ ⊤ by simp) (C := (1:ℝ)))).mono' c.meas.aestronglyMeasurable (Eventually.of_forall c.b_le)

theorem integral_le : (∫ u, |c.b u|) ≤ 1 := by
  have h := integral_mono c.integrable.abs
    ((integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (show volume (Ioc (0:ℝ) 1) ≠ ⊤ by simp) (C := (1:ℝ)))) c.b_le
  simpa [integral_indicator measurableSet_Ioc, setIntegral_const] using h

/-- Restrict the intensity of the jumps to `(a,d]`. -/
def intensity (a d : ℝ) : Measure ℝ :=
  (volume.restrict (Ioc a d)).withDensity (fun u ↦ ENNReal.ofReal (c.b u / u))

instance intensity_finite (a d : ℝ) : IsFiniteMeasure (c.intensity a d) := by
  apply isFiniteMeasure_withDensity
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a d)] fun u ↦ c.b u / u := by
    filter_upwards with u
    by_cases hu : u ∈ Ioc (0:ℝ) 1
    · exact div_nonneg (c.bounds u).1 hu.1.le
    · simp [c.off u hu]
  exact (lintegral_ofReal_ne_top_iff_integrable
    (c.finite.integrableOn.aestronglyMeasurable) hnn).mpr c.finite.integrableOn

theorem intensity_support (a d : ℝ) : ∀ᵐ u ∂c.intensity a d, a < u := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun _ hu ↦ hu.1

theorem intensity_mass {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    (c.intensity a d).real univ = ∫ u in Ioc a d, c.b u / u := by
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc a d)] fun u ↦ c.b u / u :=
    ae_restrict_of_forall_mem measurableSet_Ioc
      (fun u hu ↦ div_nonneg (c.bounds u).1 (ha.trans hu.1.le))
  rw [measureReal_def, intensity, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal c.finite.integrableOn hnn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn)]

theorem intensity_split {σ : ℝ} (hσ : 0 ≤ σ) (hσ' : σ ≤ 1) :
    c.intensity 0 1 = c.intensity 0 σ + c.intensity σ 1 := by
  unfold intensity
  rw [← withDensity_add_measure, ← Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc, Ioc_union_Ioc_eq_Ioc hσ hσ']

theorem weighted_intensity {a : ℝ} (ha : 0 ≤ a) (d : ℝ) :
    weighted (c.intensity a d) =
      volume.withDensity (fun u ↦ ENNReal.ofReal ((Ioc a d).indicator c.b u)) := by
  unfold weighted intensity
  rw [← withDensity_mul _ (by fun_prop) (by fun_prop)]
  have hid : (fun u ↦ ENNReal.ofReal ((Ioc a d).indicator c.b u)) =
      (Ioc a d).indicator (fun u ↦ ENNReal.ofReal (c.b u)) := by
    ext u
    by_cases hu : u ∈ Ioc a d <;> simp [hu]
  rw [hid, withDensity_indicator measurableSet_Ioc]
  apply withDensity_congr_ae
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro u hu
  have hu' := ha.trans_lt hu.1
  simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (div_nonneg (c.bounds u).1 hu'.le),
    div_mul_cancel₀ _ hu'.ne']

private lemma integrable_weight_cos (w : ℝ) :
    Integrable (fun u ↦ c.b u / u * cos (w*u)) := by
  apply c.finite.mul_bdd (c := 1) (by fun_prop)
  exact Eventually.of_forall (fun u ↦ by simpa using abs_cos_le_one (w*u))

theorem integrable_weight_loss (w : ℝ) :
    Integrable (fun u ↦ c.b u * (1 - cos (w*u)) / u) := by
  convert c.finite.sub (c.integrable_weight_cos w) using 1
  ext u
  simp only [Pi.sub_apply]
  ring

theorem charFun_small (σ w : ℝ) :
    ‖charFun (jumpLaw (c.intensity 0 σ)) w‖ =
      exp (-(∫ u in Ioc 0 σ, c.b u * (1 - cos (w*u)) / u)) := by
  have hi : Integrable (fun x : ℝ ↦ Complex.exp (w * x * Complex.I)) (c.intensity 0 σ) :=
    (integrable_const (1 : ℝ)).mono (by fun_prop) (by simp [← Complex.ofReal_mul])
  have he : (charFun (c.intensity 0 σ) w).re =
      ∫ u in Ioc 0 σ, c.b u / u * cos (w*u) := by
    rw [charFun_apply_real]
    change RCLike.re (∫ x : ℝ, Complex.exp (w * x * Complex.I) ∂c.intensity 0 σ) = _
    rw [← integral_re hi, intensity, integral_withDensity_eq_integral_toReal_smul
        (by fun_prop) (by simp)]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro u hu
    dsimp only
    rw [ENNReal.toReal_ofReal (div_nonneg (c.bounds u).1 hu.1.le), smul_eq_mul]
    simp only [RCLike.re_to_complex, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [jumpLaw_charFun, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re, he,
    intensity_mass c le_rfl, ← integral_sub (c.integrable_weight_cos w).integrableOn
      c.finite.integrableOn, ← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with u
  ring

end Color

/-- The completion probability for a given function and a law. -/
def completed (b : ℝ → ℝ) (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ x, b (t-x) ∂μ

theorem completed_measurable {μ : Measure ℝ} [SFinite μ] {b : ℝ → ℝ} (hb : Measurable b) :
    Measurable (completed b μ) := by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  apply Measurable.stronglyMeasurable
  unfold Function.uncurry
  fun_prop

theorem completed_range {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ → ℝ}
    (hb : ∀ u, b u ∈ Icc (0:ℝ) 1) (t : ℝ) :
    completed b μ t ∈ Icc (0:ℝ) 1 := by
  have h₀ : 0 ≤ completed b μ t := integral_nonneg fun _ ↦ (hb _).1
  refine ⟨h₀, ?_⟩
  rw [← abs_of_nonneg h₀, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := 1) ?_).trans (by simp)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (hb _).1]
  exact (hb _).2

/-- The convolution with a bounded density can be written as a density. -/
theorem conv_density {C : ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ] {b : ℝ → ℝ}
    (hb : Measurable b) (h₁ : ∀ u, b u ∈ Icc (0:ℝ) C) :
    μ ∗ volume.withDensity (fun u ↦ ENNReal.ofReal (b u)) =
      volume.withDensity (fun t ↦ ENNReal.ofReal (completed b μ t)) := by
  apply Measure.ext_of_lintegral
  intro f hf
  rw [Measure.lintegral_conv hf,
    lintegral_withDensity_eq_lintegral_mul _ (completed_measurable hb).ennreal_ofReal hf]
  have he (x : ℝ) : ∫⁻ y, f (x+y) ∂volume.withDensity (fun u ↦ ENNReal.ofReal (b u)) =
      ∫⁻ t, ENNReal.ofReal (b (t-x)) * f t := by
    rw [lintegral_withDensity_eq_lintegral_mul _ hb.ennreal_ofReal (by fun_prop),
      ← lintegral_add_left_eq_self (fun t ↦ ENNReal.ofReal (b (t-x)) * f t) x]
    simp only [Pi.mul_apply, add_sub_cancel_left]
  simp_rw [he]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  apply lintegral_congr
  intro t
  have hi : Integrable (fun x ↦ b (t-x)) μ :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) C
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (h₁ _).1]
        exact (h₁ _).2)
  simp only [Pi.mul_apply, completed, ofReal_integral_eq_lintegral_ofReal hi
    (Eventually.of_forall fun x ↦ (h₁ _).1)]
  rw [lintegral_mul_const _ (by fun_prop)]

namespace Color

variable (c : Color)

/-- The sum of jumps on the full interval. -/
def law : Measure ℝ := jumpLaw (c.intensity 0 1)

instance probability_law : IsProbabilityMeasure c.law := by
  unfold law
  infer_instance

/-- Probability of completing the sum with one term of this color. -/
def q : ℝ → ℝ := completed c.b c.law

theorem q_mem (t : ℝ) : c.q t ∈ Icc (0:ℝ) 1 := completed_range c.bounds t

theorem weighted_law : weighted c.law = volume.withDensity (fun t ↦ ENNReal.ofReal (c.q t)) := by
  have h : (Ioc (0:ℝ) 1).indicator c.b = c.b := by
    ext u
    by_cases hu : u ∈ Ioc (0:ℝ) 1
    · exact indicator_of_mem hu c.b
    · rw [indicator_of_notMem hu, c.off u hu]
  unfold q law
  rw [weighted_jumpLaw ((c.intensity_support 0 1).mono (fun _ hu ↦ hu.le)),
    weighted_intensity c le_rfl, h, conv_density c.meas c.bounds]

private lemma simplify_weight {μ : Measure ℝ} {a : ℝ} (ha : 0 ≤ a) :
    (weighted μ).withDensity (fun t ↦ ENNReal.ofReal ((Ioi a).indicator (fun x ↦ 1 / x) t)) =
      μ.restrict (Ioi a) := by
  unfold weighted
  rw [← withDensity_mul _ (by fun_prop)
    ((Measurable.indicator (by fun_prop) measurableSet_Ioi).ennreal_ofReal),
    ← withDensity_indicator_one measurableSet_Ioi]
  apply withDensity_congr_ae
  filter_upwards with t
  simp only [Pi.mul_apply]
  by_cases ht : t ∈ Ioi a
  · have ht' := ha.trans_lt ht
    simp [ht, ← ENNReal.ofReal_mul ht'.le, ht'.ne']
  · simp [ht]

/-- Density of the nonzero part of the law above a fixed cutoff. -/
theorem density_above {a : ℝ} (ha : 0 < a) :
    ∃ l : ℝ → ℝ, Measurable l ∧ Integrable l ∧ (∀ t, l t ∈ Icc (0:ℝ) (1/a)) ∧
      (∫ t, l t) ≤ 1 ∧
      jumpLaw (c.intensity a 1) = ENNReal.ofReal (exp (-(∫ u in Ioc a 1, c.b u / u))) •
        Measure.dirac 0 + volume.withDensity (fun t ↦ ENNReal.ofReal (l t)) := by
  let μ := jumpLaw (c.intensity a 1)
  let b := (Ioc a 1).indicator c.b
  let w := (Ioi a).indicator (fun x ↦ 1 / x)
  have hb : Measurable b := c.meas.indicator measurableSet_Ioc
  have hw : Measurable w := Measurable.indicator (by fun_prop) measurableSet_Ioi
  have hb₁ : ∀ t, b t ∈ Icc (0:ℝ) 1 := by
    intro t
    by_cases ht : t ∈ Ioc a 1
    · simpa [b, ht] using c.bounds t
    · simp [b, ht]
  let l := fun t ↦ completed b μ t * w t
  have hlm : Measurable l := (completed_measurable hb).mul hw
  have hl₁ : ∀ t, l t ∈ Icc (0:ℝ) (1/a) := by
    intro t
    have hp := completed_range (μ := μ) hb₁ t
    have hw₁ : w t ∈ Icc (0:ℝ) (1/a) := by
      by_cases ht : t ∈ Ioi a
      · rw [show w t = _ from indicator_of_mem ht (fun x ↦ 1 / x)]
        exact ⟨(one_div_pos.mpr (ha.trans ht)).le, one_div_le_one_div_of_le ha ht.le⟩
      · simp [w, ht, ha.le]
    exact ⟨mul_nonneg hp.1 hw₁.1, (mul_le_of_le_one_left hw₁.1 hp.2).trans hw₁.2⟩
  have hd : μ.restrict (Ioi a) = volume.withDensity (fun t ↦ ENNReal.ofReal (l t)) := by
    have hμ : weighted μ = volume.withDensity (fun t ↦ ENNReal.ofReal (completed b μ t)) := by
      unfold μ
      rw [weighted_jumpLaw ((c.intensity_support a 1).mono
        (fun _ hu ↦ (ha.trans hu).le)), c.weighted_intensity ha.le, conv_density hb hb₁]
    rw [← simplify_weight ha.le, hμ,
      ← withDensity_mul _ (completed_measurable hb).ennreal_ofReal hw.ennreal_ofReal]
    apply withDensity_congr_ae
    filter_upwards with t
    exact (ENNReal.ofReal_mul (completed_range (μ := μ) hb₁ t).1).symm
  have hle : (∫⁻ t, ENNReal.ofReal (l t)) ≤ 1 := by
    have h := (Measure.restrict_le_self (μ := μ) (s := Ioi a) univ)
    rwa [hd, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ] at h
  have hn : 0 ≤ᵐ[volume] l := Eventually.of_forall (fun t ↦ (hl₁ t).1)
  refine ⟨l, hlm, (lintegral_ofReal_ne_top_iff_integrable hlm.aestronglyMeasurable hn).mp
    (ne_of_lt (hle.trans_lt ENNReal.one_lt_top)), hl₁, ?_, ?_⟩
  · rw [integral_eq_lintegral_of_nonneg_ae hn hlm.aestronglyMeasurable]
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hle
  · rw [← hd, ← c.intensity_mass ha.le]
    exact jumpLaw_separate ha.le (c.intensity_support a 1)

end Color

end Erdos490

module

public import Erdos490.FourierDensity

/-!
# Dilation and additional intervals

Keep the old color up to `s` and dilate it by `1/s`. An old target
`s*t` requires that no jump exceed `s` whenever `t ≤ 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal Topology

namespace Erdos490.Color

variable (c : Color)

/-- Left continuity of the indicator is enough even at atoms. -/
theorem q_left (hl : ∀ x, ContinuousWithinAt c.b (Iic x) x) (t : ℝ) :
    ContinuousWithinAt c.q (Iic t) t := by
  unfold ContinuousWithinAt q completed
  apply tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1:ℝ))
  · exact Eventually.of_forall (fun _ ↦ Measurable.aestronglyMeasurable (by fun_prop))
  · exact Eventually.of_forall (fun _ ↦ Eventually.of_forall (fun _ ↦ c.abs_le_one _))
  · exact integrable_const _
  · filter_upwards with x
    have h : ContinuousWithinAt (fun z : ℝ ↦ z - x) (Iic t) t := by fun_prop
    exact ContinuousWithinAt.comp (f := fun z : ℝ ↦ z - x)
      (hl (t-x)) h (fun _ hu ↦ sub_le_sub hu le_rfl)

private lemma int_intensity (s : ℝ) (f : ℝ → ℂ) :
    ∫ u, f u ∂c.intensity 0 s = ∫ u in Ioc 0 s, (c.b u / u) • f u := by
  rw [intensity, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (c.bounds _).1 hu.1.le)]

/-- The jump intensity is invariant under a simultaneous change of scale
and color intervals. -/
theorem intensity_scale (d : Color) {s : ℝ} (hs : 0 < s)
    (hd : ∀ u, u ≤ 1 → d.b u = c.b (s*u)) :
    (d.intensity 0 1).map (s • ·) = c.intensity 0 s := by
  apply Measure.ext_of_charFun
  funext w
  rw [charFun_apply_real, charFun_apply_real, integral_map (by fun_prop) (by fun_prop),
    d.int_intensity, c.int_intensity]
  have h := intervalIntegral.smul_integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun u ↦ (c.b u / u) • Complex.exp (w * u * Complex.I)) s
  rw [mul_zero, mul_one, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le hs.le, ← integral_smul] at h
  rw [← h]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u hu
  dsimp only
  rw [hd u hu.2, smul_eq_mul, smul_smul, ← mul_div_assoc,
    mul_div_mul_left _ _ hs.ne']

theorem law_scale (d : Color) {s : ℝ} (hs : 0 < s)
    (hd : ∀ u, u ≤ 1 → d.b u = c.b (s*u)) :
    d.law.map (s • ·) = jumpLaw (c.intensity 0 s) := by
  rw [← c.intensity_scale d hs hd, law]
  apply Measure.ext_of_charFun
  funext w
  rw [charFun_map_smul, jumpLaw_charFun, jumpLaw_charFun, charFun_map_smul,
    measureReal_def, measureReal_def, Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ]

theorem law_support : ∀ᵐ u ∂c.law, 0 ≤ u := by
  rw [law, jumpLaw_separate le_rfl (c.intensity_support 0 1), ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure (by simp) _, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact le_of_lt hu

theorem integrable_shift (μ : Measure ℝ) [IsFiniteMeasure μ] (t : ℝ) :
    Integrable (fun y ↦ c.b (t-y)) μ :=
  Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    (Eventually.of_forall fun _ ↦ c.abs_le_one _)

/-- Exact identity for completion probabilities at targets up to one. -/
theorem q_scale (d : Color) {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : t ≤ 1)
    (hd : ∀ u, u ≤ 1 → d.b u = c.b (s*u)) :
    c.q (s*t) = exp (-(∫ u in Ioc s 1, c.b u / u)) * d.q t := by
  let μ := jumpLaw (c.intensity 0 s)
  let ν := jumpLaw (c.intensity s 1)
  have hμ : ∀ᵐ u ∂μ, 0 ≤ u := by
    unfold μ
    rw [← c.law_scale d hs hd, ae_map_iff (by fun_prop) (by measurability)]
    filter_upwards [d.law_support] with u hu
    exact mul_nonneg hs.le hu
  have he : ∫ u, c.b (s*t-u) ∂μ = d.q t := by
    unfold μ q completed
    rw [← c.law_scale d hs hd, integral_map (by fun_prop)
      (Measurable.aestronglyMeasurable (by fun_prop))]
    apply integral_congr_ae
    filter_upwards [d.law_support] with u hu
    rw [hd _ (by linarith : t-u ≤ 1), mul_sub, smul_eq_mul]
  have hz : ∫ y, c.b (s*t-y) ∂((ν.restrict (Ioi s)) ∗ μ) = 0 := by
    rw [integral_conv (c.integrable_shift _ _)]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    apply integral_eq_zero_of_ae
    filter_upwards [hμ] with u hu
    have h := mul_le_of_le_one_right hs.le ht
    exact c.off _ (fun hz ↦ by linarith [hz.1, show s < y from hy])
  have h : c.law = ENNReal.ofReal (exp (-(∫ u in Ioc s 1, c.b u / u))) • μ +
      ν.restrict (Ioi s) ∗ μ := by
    unfold law
    rw [c.intensity_split hs.le hs', jumpLaw_add, Measure.conv_comm,
      jumpLaw_separate hs.le (c.intensity_support s 1), Measure.add_conv,
      Measure.conv_smul_left, Measure.dirac_zero_conv, c.intensity_mass hs.le]
  have hi := c.integrable_shift c.law (s*t)
  rw [h] at hi
  unfold q completed
  rw [h, integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
    hz, add_zero, integral_smul_measure, he, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  rfl

theorem q_scale_le (d : Color) {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : t ≤ 1)
    (hd : ∀ u, u ≤ 1 → d.b u = c.b (s*u)) : c.q (s*t) ≤ d.q t := by
  rw [c.q_scale d hs hs' ht hd, ← c.intensity_mass hs.le]
  exact mul_le_of_le_one_left (d.q_mem t).1
    (exp_le_one_iff.mpr (neg_nonpos.mpr measureReal_nonneg))

theorem law_add (d e : Color) (h : ∀ x, d.b x = c.b x + e.b x) :
    d.law = e.law ∗ c.law := by
  unfold law
  rw [← jumpLaw_add]
  congr 1
  unfold intensity
  rw [← withDensity_add_left (by fun_prop)]
  apply withDensity_congr_ae
  apply ae_restrict_of_forall_mem measurableSet_Ioc
  intro u hu
  simp only [Pi.add_apply, h, add_div, ENNReal.ofReal_add (div_nonneg (c.bounds u).1 hu.1.le)
    (div_nonneg (e.bounds u).1 hu.1.le), add_comm]

/-- If we add an extra interval, we may still insist on completing the
sum with one of the old intervals. -/
theorem q_extra (d e : Color) (h : ∀ x, d.b x = c.b x + e.b x) (t : ℝ) :
    (∫ y, c.q (t-y) ∂e.law) ≤ d.q t := by
  have he : (∫ y, c.q (t-y) ∂e.law) = ∫ y, c.b (t-y) ∂d.law := by
    rw [c.law_add d e h, integral_conv (c.integrable_shift _ _)]
    simp only [q, completed, sub_sub]
  rw [he]
  apply integral_mono (c.integrable_shift d.law t) (d.integrable_shift d.law t)
  intro y
  dsimp only
  rw [h]
  exact le_add_of_nonneg_right (e.bounds _).1

/-- In particular, for a dilated color with extra intervals the original
completion probability remains a lower bound after a random shift. -/
theorem q_scale_extra (d e a : Color) {s t : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (ht : t ≤ 1)
    (hd : ∀ u, u ≤ 1 → d.b u = c.b (s*u)) (ha : ∀ x, a.b x = d.b x + e.b x) :
    (∫ y, c.q (s*(t-y)) ∂e.law) ≤ a.q t := by
  have hi (k : Color) (f : ℝ → ℝ) (hf : Measurable f) :
      Integrable (fun y ↦ k.q (f y)) e.law := by
    have hq : Measurable k.q := completed_measurable k.meas
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (k.q_mem _).1]
    exact (k.q_mem _).2
  refine le_trans ?_ (d.q_extra a e ha t)
  apply integral_mono_ae (hi c _ (by fun_prop)) (hi d _ (by fun_prop))
  filter_upwards [e.law_support] with y hy
  exact c.q_scale_le d hs hs' (by linarith) hd

theorem law_mean :
    (∫⁻ y, ENNReal.ofReal y ∂c.law) = ENNReal.ofReal (∫ u, c.b u) := by
  have h : weighted c.law = c.law ∗ weighted (c.intensity 0 1) :=
    weighted_jumpLaw ((c.intensity_support 0 1).mono (fun _ hu ↦ hu.le))
  have he : (Ioc (0:ℝ) 1).indicator c.b = c.b := by
    ext u
    by_cases hu : u ∈ Ioc (0:ℝ) 1
    · exact indicator_of_mem hu c.b
    · rw [indicator_of_notMem hu, c.off u hu]
  rw [c.weighted_intensity le_rfl, he, Measure.conv] at h
  have h' := congrArg (fun μ : Measure ℝ ↦ μ univ) h
  unfold weighted at h'
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ] at h'
  rw [h', ← univ_prod_univ, Measure.prod_prod, measure_univ, one_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal c.integrable (Eventually.of_forall fun u ↦ (c.bounds u).1)]

/-- Markov's bound for the extra shift, whose mean is the total length
of the extra intervals. -/
theorem law_tail {δ : ℝ} (hδ : 0 < δ) :
    c.law (Ici δ) ≤ ENNReal.ofReal (∫ u, c.b u) / ENNReal.ofReal δ := by
  rw [← c.law_mean]
  refine le_trans (measure_mono ?_)
    (meas_ge_le_lintegral_div (μ := c.law) (f := ENNReal.ofReal)
      (by fun_prop) (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top)
  exact fun _ hu ↦ ENNReal.ofReal_le_ofReal hu

private lemma interval_left (x a b : ℝ) :
    ∀ᶠ y in 𝓝[≤] x, y ∈ Ioc a b ↔ x ∈ Ioc a b := by
  rcases le_or_gt x a with h | h
  · filter_upwards [eventually_mem_nhdsWithin] with y hy
    exact iff_of_false (fun hz ↦ (not_lt.mpr (hy.trans h)) hz.1)
      (fun hz ↦ (not_lt.mpr h) hz.1)
  rcases le_or_gt x b with hx | hx
  · filter_upwards [Ioc_mem_nhdsLE h] with y hy
    exact iff_of_true ⟨hy.1, hy.2.trans hx⟩ ⟨h, hx⟩
  · filter_upwards [Ioc_mem_nhdsLE hx] with y hy
    exact iff_of_false (fun hz ↦ (not_le.mpr hy.1) hz.2)
      (fun hz ↦ (not_le.mpr hx) hz.2)

/-- The endpoint convention for a finite interval partition gives the
particular left-continuity assertion used by the red construction. -/
theorem q_intervals_left {ι : Type*} (s : Finset ι) (a b : ι → ℝ)
    (hc : c.b = (⋃ i ∈ s, Ioc (a i) (b i)).indicator (fun _ ↦ (1:ℝ))) (t : ℝ) :
    ContinuousWithinAt c.q (Iic t) t := by
  apply c.q_left _ t
  intro x
  refine (continuousWithinAt_const (b := c.b x)).congr_of_eventuallyEq ?_ rfl
  have hev : ∀ᶠ y in 𝓝[≤] x, ∀ i ∈ s, y ∈ Ioc (a i) (b i) ↔ x ∈ Ioc (a i) (b i) :=
    (eventually_all_finset s).mpr (fun _ _ ↦ interval_left _ _ _)
  filter_upwards [hev] with y hy
  have he : y ∈ (⋃ i ∈ s, Ioc (a i) (b i)) ↔ x ∈ (⋃ i ∈ s, Ioc (a i) (b i)) := by
    simp only [mem_iUnion]
    exact exists_congr fun i ↦ exists_congr fun hi ↦ hy i hi
  rw [hc]
  by_cases hx : x ∈ ⋃ i ∈ s, Ioc (a i) (b i)
  · rw [indicator_of_mem (he.mpr hx), indicator_of_mem hx]
  · rw [indicator_of_notMem (mt he.mp hx), indicator_of_notMem hx]


/-- Construct the dilation of a color that vanishes below a positive
cutoff. The old cutoff may depend on the table size. -/
def dilate {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hoff : ∀ u, u ≤ a → c.b u = 0) : Color where
  b := (Ioc 0 1).indicator (fun u ↦ c.b (s*u))
  meas := Measurable.indicator (by fun_prop) measurableSet_Ioc
  bounds := by
    intro u
    by_cases hu : u ∈ Ioc (0:ℝ) 1
    · simpa [hu] using c.bounds (s*u)
    · simp [hu]
  off := fun _ hu ↦ indicator_of_notMem hu _
  finite := by
    have h : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ ↦ s/a)) :=
      (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp))
    apply h.mono' (Measurable.aestronglyMeasurable (by fun_prop (disch := measurability)))
    filter_upwards with u
    by_cases hu : u ∈ Ioc (0:ℝ) 1
    · rw [indicator_of_mem hu, indicator_of_mem hu, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (c.bounds _).1 hu.1.le)]
      rcases le_or_gt (s*u) a with h | h
      · rw [hoff _ h, zero_div]
        positivity
      rw [div_le_div_iff₀ hu.1 ha]
      exact (mul_le_of_le_one_left ha.le (c.bounds _).2).trans h.le
    · simp [hu]

theorem dilate_b {a s : ℝ} (ha : 0 < a) (hs : 0 < s) (hoff : ∀ u, u ≤ a → c.b u = 0)
    (u : ℝ) (hu : u ≤ 1) : (c.dilate ha hs hoff).b u = c.b (s*u) := by
  by_cases ht : 0 < u
  · exact indicator_of_mem (show u ∈ Ioc (0:ℝ) 1 from ⟨ht, hu⟩) (fun z ↦ c.b (s*z))
  · simp [dilate, ht, hoff _ ((mul_nonpos_of_nonneg_of_nonpos hs.le (le_of_not_gt ht)).trans ha.le)]

theorem interval_mean {a d : ℝ} (had : a ≤ d)
    (hc : c.b = (Ioc a d).indicator (fun _ ↦ (1:ℝ))) :
    (∫⁻ y, ENNReal.ofReal y ∂c.law) = ENNReal.ofReal (d-a) := by
  rw [law_mean, hc, integral_indicator measurableSet_Ioc, setIntegral_const,
    smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le had]

end Erdos490.Color

module

public import Mathlib

/-!
# Fourier estimates for the continuity argument in Section 5

The real Fourier transform in Mathlib uses the phase `-2π * x * ξ`.
The estimates below use the angular frequency `-2π * ξ`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set FourierTransform
open scoped ContDiff SchwartzMap Topology

namespace Erdos490

private lemma integrable_fourier_continuous {f : ℝ → ℂ} (hf : Integrable f) :
    Continuous (𝓕 f) := by
  rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr hf)]
  exact BoundedContinuousFunction.continuous _

/-- For functions in both L¹ and L², the Fourier integral represents the
L² Fourier transform. Test against smooth functions of compact support. -/
theorem fourier_L2_ae {f : ℝ → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 f := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (integrable_fourier_continuous hf).locallyIntegrable
  intro g gd gc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := gc.comp_left rfl
  have h₃ : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let φ := h₁.toSchwartzMap h₃
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h₂.toLp f)) φ := by
      simp [φ]
    _ = Lp.toTemperedDistribution (h₂.toLp f) (𝓕 φ) := by
      rw [← Lp.fourier_toTemperedDistribution_eq, TemperedDistribution.fourier_apply]
    _ = ∫ ξ, (𝓕 (φ : ℝ → ℂ)) ξ • f ξ := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      simp only [hx, SchwartzMap.fourier_coe]
    _ = ∫ x, φ x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ ℝ) continuous_fourierChar continuous_inner φ.integrable hf
    _ = _ := by simp [φ]

private lemma fourier_shift (v : ℝ → ℂ) (h ξ : ℝ) :
    𝓕 (fun t ↦ v (t + h)) ξ = (𝐞 (ξ * h) : ℂ) * 𝓕 v ξ := by
  have h₁ := congrFun (VectorFourier.fourierIntegral_comp_add_right
    𝐞 volume (innerₗ ℝ) v h) ξ
  simpa only [Function.comp_def, Real.inner_apply, Circle.smul_def, smul_eq_mul]
    using! h₁

private lemma fourier_difference {v : ℝ → ℂ} (hv : Integrable v) (h ξ : ℝ) :
    𝓕 (fun t ↦ v (t + h) - v t) ξ = ((𝐞 (ξ * h) : ℂ) - 1) * 𝓕 v ξ := by
  rw [sub_mul, one_mul, ← fourier_shift]
  simp only [Real.fourier_eq, smul_sub]
  rw [integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr (hv.comp_add_right h))
    ((Real.fourierIntegral_convergent_iff ξ).mpr hv)]

private lemma phase_shift_le (h ξ : ℝ) :
    ‖(𝐞 (ξ * h) : ℂ) - 1‖ ≤ |-(2 * π) * ξ| * |h| := by
  rw [Real.fourierChar_apply, mul_comm _ Complex.I, ← mul_assoc, neg_mul, abs_neg,
    ← abs_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

private lemma phase_shift_le_two (h ξ : ℝ) : ‖(𝐞 (ξ * h) : ℂ) - 1‖ ≤ 2 := by
  simpa [one_add_one_eq_two] using (norm_sub_le (𝐞 (ξ * h) : ℂ) 1)

/-- Splitting at angular frequency `T` gives the L² translation estimate
for the convolution `v` of a large-jump density `l` and a small-jump law `ρ`. -/
theorem translation_bound {l v : ℝ → ℂ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hl : Integrable l) (hl₂ : MemLp l 2) (hv : Integrable v) (hv₂ : MemLp v 2)
    (hprod : ∀ ξ, 𝓕 v ξ = charFun ρ (-(2 * π) * ξ) * 𝓕 l ξ)
    {T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ) (htail : ∀ w : ℝ, T ≤ |w| → ‖charFun ρ w‖ ≤ δ)
    (h : ℝ) :
    let hd : MemLp (fun t ↦ v (t + h) - v t) 2 := (hv₂.comp_measurePreserving (measurePreserving_add_right volume h)).sub hv₂
    ‖hd.toLp _‖ ≤ (T * |h| + 2 * δ) * ‖hl₂.toLp l‖ := by
  intro hd
  rw [← Lp.norm_fourier_eq (hd.toLp _), ← Lp.norm_fourier_eq (hl₂.toLp l)]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  have hd₁ : Integrable (fun t ↦ v (t + h) - v t) :=
    (hv.comp_add_right h).sub hv
  filter_upwards [fourier_L2_ae hd₁ hd, fourier_L2_ae hl hl₂] with ξ hx hy
  rw [hx, hy, fourier_difference hv, hprod, norm_mul, norm_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rcases le_total |-(2 * π) * ξ| T with hlow | hhigh
  · refine le_trans (mul_le_mul ((phase_shift_le h ξ).trans
        (mul_le_mul_of_nonneg_right hlow (abs_nonneg h)))
        (norm_charFun_le_one _) (norm_nonneg _) (by positivity)) ?_
    rw [mul_one]
    exact le_add_of_nonneg_right (by positivity)
  · refine le_trans (mul_le_mul (phase_shift_le_two h ξ) (htail _ hhigh)
        (norm_nonneg _) (by norm_num)) ?_
    exact le_add_of_nonneg_left (by positivity)

/-- Convolution of a density with a finite measure. -/
def smoothBy (ρ : Measure ℝ) (l : ℝ → ℂ) (t : ℝ) : ℂ := ∫ y, l (t - y) ∂ρ

private lemma integrable_shifted {ρ : Measure ℝ} [IsFiniteMeasure ρ] {l : ℝ → ℂ}
    (hlm : Measurable l) (hl : Integrable l) :
    Integrable (fun p : ℝ × ℝ ↦ l (p.1 - p.2)) (volume.prod ρ) := by
  apply (integrable_prod_iff' (Measurable.aestronglyMeasurable (by fun_prop))).mpr
  simp only [integral_sub_right_eq_self (fun x ↦ ‖l x‖)]
  exact ⟨Eventually.of_forall (fun y ↦ hl.comp_sub_right y), integrable_const _⟩

theorem integrable_smoothBy {ρ : Measure ℝ} [IsFiniteMeasure ρ] {l : ℝ → ℂ}
    (hlm : Measurable l) (hl : Integrable l) :
    Integrable (smoothBy ρ l) :=
  (integrable_shifted hlm hl).integral_prod_left

theorem fourier_smoothBy {ρ : Measure ℝ} [IsFiniteMeasure ρ] {l : ℝ → ℂ}
    (hlm : Measurable l) (hl : Integrable l) (ξ : ℝ) :
    𝓕 (smoothBy ρ l) ξ = charFun ρ (-(2 * π) * ξ) * 𝓕 l ξ := by
  rw [Real.fourier_eq]
  simp only [smoothBy, Circle.smul_def, smul_eq_mul, ← integral_const_mul]
  rw [integral_integral_swap]
  · rw [charFun_apply_real, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with y
    change 𝓕 (fun t ↦ l (t - y)) ξ = _
    simp only [sub_eq_add_neg, fourier_shift, Real.fourierChar_apply]
    push_cast
    ring_nf
  · apply (integrable_shifted (ρ := ρ) hlm hl).mono
    · unfold Function.uncurry
      apply Measurable.aestronglyMeasurable
      fun_prop
    · filter_upwards with p
      simp [Function.uncurry]

private theorem memLp_two_of_bound {f : ℝ → ℂ} {c : ℝ} (hf : Integrable f)
    (hc : ∀ x, ‖f x‖ ≤ c) : MemLp f 2 := by
  apply (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mpr
  apply (hf.norm.const_mul c).mono' (hf.aestronglyMeasurable.norm.pow 2)
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)

private theorem norm_toL2_sq {f : ℝ → ℂ} (hf : MemLp f 2) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

private theorem norm_toL2_le {f : ℝ → ℂ} {c : ℝ} (hf : Integrable f)
    (hc : ∀ x, ‖f x‖ ≤ c) (hm : ∫ x, ‖f x‖ ≤ 1) :
    ‖(memLp_two_of_bound hf hc).toLp f‖ ≤ √c := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [norm_toL2_sq]
  have hi := (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp
    (memLp_two_of_bound hf hc)
  refine (integral_mono hi (hf.norm.const_mul c) ?_).trans ?_
  · intro x
    simp only [sq]
    exact mul_le_mul_of_nonneg_right (hc _) (norm_nonneg _)
  rw [integral_const_mul]
  exact mul_le_of_le_one_right ((norm_nonneg _).trans (hc 0)) hm

private theorem test_L2 {f : ℝ → ℂ} {b : ℝ → ℝ} (hf : MemLp f 2)
    (hb : MemLp (fun u ↦ (b u : ℂ)) 2) (x : ℝ) :
    ‖∫ t, b (x - t) * f t‖ ≤ ‖hb.toLp _‖ * ‖hf.toLp f‖ := by
  have hbx := hb.comp_measurePreserving (volume.measurePreserving_sub_left x)
  have hn : ‖hbx.toLp _‖ = ‖hb.toLp _‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_toL2_sq, norm_toL2_sq]
    exact integral_sub_left_eq_self (fun u ↦ ‖(b u : ℂ)‖ ^ 2) volume x
  rw [← hn]
  refine le_trans (le_of_eq ?_) (norm_inner_le_norm (𝕜 := ℂ) (hbx.toLp _) (hf.toLp f))
  rw [L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hbx.coeFn_toLp] with t ht ht'
  simp [ht, ht', RCLike.inner_apply, mul_comm]

/-- The contribution to `b * μ` from at least one jump above the cutoff. -/
def smoothedTest (b l : ℝ → ℝ) (ρ : Measure ℝ) (x : ℝ) : ℝ :=
  ∫ t, b (x - t) * ∫ y, l (t - y) ∂ρ

private lemma test_shift (b l : ℝ → ℝ) (ρ : Measure ℝ) (x h : ℝ) :
    (smoothedTest b l ρ (x + h) : ℂ) =
      ∫ t, (b (x - t) : ℂ) * smoothBy ρ (fun u ↦ (l u : ℂ)) (t + h) := by
  unfold smoothedTest
  rw [← integral_add_right_eq_self _ h, ← integral_complex_ofReal]
  simp [smoothBy, integral_complex_ofReal]

private lemma integrable_test {b : ℝ → ℝ} (hb : Measurable b) (hb₁ : ∀ u, |b u| ≤ 1)
    {v : ℝ → ℂ} (hv : Integrable v) (x : ℝ) :
    Integrable (fun t ↦ (b (x - t) : ℂ) * v t) := by
  refine hv.bdd_mul (c := 1) (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  exact Eventually.of_forall (fun t ↦ by simpa using hb₁ (x - t))

private lemma abs_sub_smoothedTest {b l : ℝ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    (hb : Measurable b) (hb₁ : ∀ u, |b u| ≤ 1)
    (hl : Integrable l) (hlm : Measurable l) (x h : ℝ) :
    let v := smoothBy ρ (fun u ↦ (l u : ℂ))
    |smoothedTest b l ρ (x + h) - smoothedTest b l ρ x| =
      ‖∫ t, (b (x - t) : ℂ) * (v (t + h) - v t)‖ := by
  intro v
  have hv : Integrable v := integrable_smoothBy (by fun_prop) hl.ofReal
  have hx := test_shift b l ρ x 0
  simp only [add_zero] at hx
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, test_shift, hx,
    ← integral_sub (integrable_test hb hb₁ (hv.comp_add_right h) x) (integrable_test hb hb₁ hv x)]
  simp only [mul_sub, v]

/-- Pointwise translation bound after allowing an exceptional event of
probability at most `ε`. The large-jump density has L∞ norm at most `C`.
The characteristic function of the small-jump sum is at most `δ` in norm
outside the angular frequency band of radius `T`. -/
theorem uniform_translation {b l q : ℝ → ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]
    {C T δ ε : ℝ} (hb : Measurable b) (hbi : Integrable b)
    (hb₁ : ∀ u, |b u| ≤ 1) (hb₂ : ∫ u, |b u| ≤ 1)
    (hl : Integrable l) (hlm : Measurable l) (hl₁ : ∀ u, |l u| ≤ C)
    (hl₂ : ∫ u, |l u| ≤ 1)
    (hT : 0 ≤ T) (hδ : 0 ≤ δ) (htail : ∀ w : ℝ, T ≤ |w| → ‖charFun ρ w‖ ≤ δ)
    (hclose : ∀ x, |q x - smoothedTest b l ρ x| ≤ ε) (x h : ℝ) :
    |q (x + h) - q x| ≤ 2 * ε + (T * |h| + 2 * δ) * √C := by
  let v := smoothBy ρ (fun u ↦ (l u : ℂ))
  have hcm : Measurable (fun u ↦ (l u : ℂ)) := by fun_prop
  have hci : Integrable (fun u ↦ (l u : ℂ)) := hl.ofReal
  have hcb : ∀ u, ‖(l u : ℂ)‖ ≤ C := by simpa
  have hbb : ∀ u, ‖(b u : ℂ)‖ ≤ 1 := by simpa
  have hv : Integrable v := integrable_smoothBy hcm hci
  have hvb : ∀ t, ‖v t‖ ≤ C := by
    intro t
    refine (norm_integral_le_of_norm_le_const (Eventually.of_forall (fun y ↦ hcb (t - y)))).trans ?_
    simp
  have hv₂ := memLp_two_of_bound hv hvb
  have hlc := memLp_two_of_bound hci hcb
  have hbc := memLp_two_of_bound hbi.ofReal hbb
  have hub : ‖hbc.toLp _‖ ≤ 1 := by
    simpa using norm_toL2_le hbi.ofReal hbb (by simpa)
  have hul : ‖hlc.toLp _‖ ≤ √C := norm_toL2_le hci hcb (by simpa)
  have hd : MemLp (fun t ↦ v (t + h) - v t) 2 :=
    (hv₂.comp_measurePreserving (measurePreserving_add_right volume h)).sub hv₂
  have hs : |smoothedTest b l ρ (x + h) - smoothedTest b l ρ x|
      ≤ (T * |h| + 2 * δ) * √C := by
    rw [abs_sub_smoothedTest hb hb₁ hl hlm]
    refine (test_L2 hd hbc x).trans ((mul_le_of_le_one_left (norm_nonneg _) hub).trans ?_)
    refine (translation_bound hci hlc hv hv₂ (fourier_smoothBy hcm hci) hT hδ htail h).trans ?_
    exact mul_le_mul_of_nonneg_left hul (by positivity)
  have h₁ := abs_le.mp (hclose x)
  have h₂ := abs_le.mp (hclose (x + h))
  have h₃ := abs_le.mp hs
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos490

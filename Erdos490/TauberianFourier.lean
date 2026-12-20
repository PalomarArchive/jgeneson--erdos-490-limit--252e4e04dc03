module

public import Mathlib

/-!
# Fourier smoothing at the boundary of a Laplace transform

Damp on the half-line, use Fourier duality, then remove the damping
on the compact frequency support. The Riemann–Lebesgue lemma applies
to the resulting boundary integral.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Real Set FourierTransform
open scoped Topology

namespace Erdos490.Primes

private def damp (f : ℝ → ℝ) (s t : ℝ) : ℂ := f t * Complex.exp (↑(-s*t))

private def freq (s y : ℝ) : ℂ :=
  (max s 0 : ℝ) + (2 * (π : ℂ) * y) * Complex.I

private lemma freq_re (s y : ℝ) : (freq s y).re = max s 0 := by
  simp [freq,Complex.mul_re,Complex.mul_im]

variable {f : ℝ → ℝ} {C : ℝ} {G : ℂ → ℂ}

private theorem damp_norm (s t : ℝ) : ‖damp f s t‖ = |f t| * exp (-s*t) := by
  simp [damp, Complex.norm_exp]

private theorem damp_int (hm : Measurable f) (hb : ∀ x, |f x| ≤ C)
    (hz : ∀ x, x < 0 → f x = 0) {s : ℝ} (hs : 0 < s) :
    Integrable (damp f s) := by
  have hi : IntegrableOn (fun t : ℝ => exp (-s*t)) (Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0)
  have h : IntegrableOn (damp f s) (Ici 0) := by
    apply (hi.const_mul C).mono' (by unfold damp; fun_prop)
    exact Eventually.of_forall fun t => by
      rw [damp_norm]
      exact mul_le_mul_of_nonneg_right (hb _) (exp_pos _).le
  apply h.integrable_of_forall_notMem_eq_zero
  intro t ht
  simp [damp,hz t (lt_of_not_ge ht)]

private theorem damp_limit (hm : Measurable f) (hb : ∀ x, |f x| ≤ C)
    (hz : ∀ x, x < 0 → f x = 0) {φ : ℝ → ℂ} (hi : Integrable (𝓕 φ)) (x : ℝ) :
    Tendsto (fun s => ∫ t, damp f s t * 𝓕 φ (t-x)) (𝓝[>] 0)
      (𝓝 (∫ t, (f t : ℂ) * 𝓕 φ (t-x))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun t => C * ‖𝓕 φ (t-x)‖) ?_ ?_ ((hi.comp_sub_right x).norm.const_mul C) ?_
  · exact Eventually.of_forall fun s => (show Measurable (damp f s) by unfold damp; fun_prop
      ).aestronglyMeasurable.mul (hi.comp_sub_right x).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with s hs
    refine Eventually.of_forall fun t => ?_
    rw [norm_mul, damp_norm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases ht : 0 ≤ t
    · exact (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_of_lt hs)) ht))).trans (hb t)
    · simpa [hz t (lt_of_not_ge ht)] using hb t
  · refine Eventually.of_forall fun t => ?_
    have h : Continuous (fun s => damp f s t * 𝓕 φ (t-x)) := by unfold damp; fun_prop
    simpa [ContinuousWithinAt,damp] using (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi (0:ℝ))

private theorem fourier_damp (he : ∀ z : ℂ, 0 < z.re →
    (∫ t : ℝ, (f t : ℂ) * Complex.exp (-z * t)) = G z)
    {s : ℝ} (hs : 0 < s) (y : ℝ) :
    𝓕 (damp f s) y = G (freq s y) := by
  rw [← he _ (by rw [freq_re, max_eq_left hs.le]; exact hs),
    fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [smul_eq_mul,damp,freq,max_eq_left hs.le]
  rw [← mul_assoc, mul_comm _ (f t : ℂ), mul_assoc, ← Complex.exp_add]
  push_cast
  congr 2
  ring

private theorem damped_swap (hm : Measurable f) (hb : ∀ x, |f x| ≤ C)
    (hz : ∀ x, x < 0 → f x = 0)
    (he : ∀ z : ℂ, 0 < z.re → (∫ t : ℝ, (f t : ℂ) * Complex.exp (-z * t)) = G z)
    {φ : ℝ → ℂ} (hi : Integrable φ) (x : ℝ) {s : ℝ} (hs : 0 < s) :
    (∫ t, damp f s t * 𝓕 φ (t-x)) =
      ∫ y : ℝ, (𝐞 (y*x) : ℂ) * (φ y * G (freq s y)) := by
  have hd := (damp_int hm hb hz hs).comp_add_right x
  have sw : (∫ t, 𝓕 φ t * damp f s (t+x)) =
      ∫ y, φ y * 𝓕 (fun t => damp f s (t+x)) y := by
    simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ ℝ) continuous_fourierChar continuous_inner hi hd
  rw [← integral_add_right_eq_self (fun t => damp f s t * 𝓕 φ (t-x)) x]
  simp only [add_sub_cancel_right]
  simp_rw [mul_comm (damp f s _)]
  rw [sw]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  have h : 𝓕 (fun t => damp f s (t+x)) y = (𝐞 (y*x) : ℂ) * 𝓕 (damp f s) y := by
    simpa only [Function.comp_def, Real.inner_apply, Circle.smul_def, smul_eq_mul]
      using! congrFun (VectorFourier.fourierIntegral_comp_add_right
        𝐞 volume (innerₗ ℝ) (damp f s) x) y
  dsimp only
  rw [h, fourier_damp he hs]
  ring

private theorem continuous_swap (hg : ContinuousOn G {z | 0 ≤ z.re})
    {φ : ℝ → ℂ} (hc : Continuous φ) (hs : HasCompactSupport φ) (x : ℝ) :
    Continuous (fun s => ∫ y : ℝ, (𝐞 (y*x) : ℂ) * (φ y * G (freq s y))) := by
  let F := fun s y : ℝ => (𝐞 (y*x) : ℂ) * (φ y * G (freq s y))
  have h : Continuous (fun p : ℝ × ℝ => G (freq p.1 p.2)) :=
    hg.comp_continuous (f := fun p : ℝ × ℝ => freq p.1 p.2) (by unfold freq; fun_prop)
      (fun p => by simp [freq_re])
  have hf : Continuous (Function.uncurry F) := by
    change Continuous (fun p : ℝ × ℝ =>
      (𝐞 (p.2*x) : ℂ) * (φ p.2 * G (freq p.1 p.2)))
    exact (show Continuous (fun p : ℝ × ℝ => (𝐞 (p.2*x) : ℂ)) by
      simp only [Real.fourierChar_apply]; fun_prop).mul ((hc.comp continuous_snd).mul h)
  have hi : Continuous (fun s => ∫ y in tsupport φ, F s y) :=
    continuous_parametric_integral_of_continuous hf hs
  apply hi.congr
  intro s
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  simp [F, image_eq_zero_of_notMem_tsupport hy]

theorem fourier_decay (hm : Measurable f) (hb : ∀ x, |f x| ≤ C)
    (hz : ∀ x, x < 0 → f x = 0)
    (hg : ContinuousOn G {z | 0 ≤ z.re})
    (he : ∀ z : ℂ, 0 < z.re → (∫ t : ℝ, (f t : ℂ) * Complex.exp (-z * t)) = G z) :
    ∀ φ : ℝ → ℂ, Continuous φ → HasCompactSupport φ → Integrable (𝓕 φ) →
      Tendsto (fun x : ℝ => ∫ t, (f t : ℂ) * 𝓕 φ (t - x)) atTop (𝓝 0) := by
  intro φ hc hs hi
  let H := fun y : ℝ => φ y * G (freq 0 y)
  have h := (Real.zero_at_infty_fourier H).comp
    (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)
  refine h.congr (fun x => ?_)
  change 𝓕 H (-x) = _
  rw [fourier_real_eq]
  simp only [H, Circle.smul_def, smul_eq_mul, mul_neg, neg_neg]
  have hh := (continuous_swap hg hc hs x).continuousAt (x := 0)
  apply tendsto_nhds_unique (hh.continuousWithinAt (s := Ioi (0:ℝ)))
  refine (damp_limit hm hb hz hi x).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hpos
  exact damped_swap hm hb hz he (hc.integrable_of_hasCompactSupport hs) x hpos

end Erdos490.Primes

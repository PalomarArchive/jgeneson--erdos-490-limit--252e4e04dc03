module

public import Erdos490.Fourier

/-!
# A nonnegative averaging kernel for the Tauberian step

The Fourier transform of a compactly supported autocorrelation is
a square. Plancherel gives integrability, and the value at zero
ensures that the total mass is positive.
-/

@[expose] public section
noncomputable section

open Filter Set Real MeasureTheory FourierTransform Topology ComplexConjugate
open scoped Convolution

namespace Erdos490.Primes

private lemma conjugate_reflection (g : ℝ → ℂ) (ξ : ℝ) :
    𝓕 (fun t => conj (g (-t))) ξ = conj (𝓕 g ξ) := by
  rw [Real.fourier_real_eq, Real.fourier_real_eq, ← integral_conj,
    ← integral_neg_eq_self _ volume]
  apply integral_congr_ae
  filter_upwards with x
  simp only [Circle.smul_def, neg_neg, neg_mul, smul_eq_mul, map_mul]
  rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, starRingEnd_self_apply]

lemma averaging_kernel :
    ∃ (φ : ℝ → ℂ) (k : ℝ → ℝ), Continuous φ ∧ HasCompactSupport φ ∧
      Continuous k ∧ Integrable k ∧ (∀ t, 0 ≤ k t) ∧ 0 < (∫ t, k t) ∧
      ∀ t, 𝓕 φ t = (k t : ℂ) := by
  let b : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hb : 0 < (∫ t, b t) :=
    b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      b.hasCompactSupport (fun _ => b.nonneg) (x := 0)
      (by rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]; exact one_ne_zero)
  let g : ℝ → ℂ := fun t => b t
  let h : ℝ → ℂ := fun t => conj (g (-t))
  let k : ℝ → ℝ := fun ξ => ‖𝓕 g ξ‖^2
  have gc : Continuous g := Complex.continuous_ofReal.comp b.continuous
  have hc : Continuous h := by unfold h; fun_prop
  have gs : HasCompactSupport g := b.hasCompactSupport.comp_left (g := Complex.ofReal) rfl
  have hs : HasCompactSupport h :=
    (gs.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (g := conj) (map_zero _)
  have gi : Integrable g := gc.integrable_of_hasCompactSupport gs
  have hi : Integrable h := hc.integrable_of_hasCompactSupport hs
  have g₂ : MemLp g 2 := gc.memLp_of_hasCompactSupport gs
  have g₃ : MemLp (𝓕 g) 2 :=
    (memLp_congr_ae (fourier_L2_ae gi g₂)).mp (Lp.memLp _)
  have ki : Integrable k := g₃.integrable_norm_pow (p := 2) (by norm_num)
  have kc : Continuous k := by
    have c : Continuous (𝓕 g) := by
      rw [← Real.fourierTransform_toLp (memLp_one_iff_integrable.mpr gi)]
      exact BoundedContinuousFunction.continuous _
    exact c.norm.pow 2
  have kp (t : ℝ) : 0 ≤ k t := sq_nonneg _
  have kn : k 0 ≠ 0 := by
    have hz : 𝓕 g 0 = Complex.ofReal (∫ t, b t) := by
      simp [Real.fourier_real_eq, g, integral_complex_ofReal]
    unfold k
    rw [hz]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr (Complex.ofReal_ne_zero.mpr hb.ne'))
  refine ⟨g ⋆[ContinuousLinearMap.mul ℂ ℂ] h, k,
    hs.continuous_convolution_right _ gi.locallyIntegrable hc, gs.convolution _ hs,
    kc, ki, kp, integral_pos_of_integrable_nonneg_nonzero kc ki kp kn, ?_⟩
  intro t
  rw [Real.fourier_mul_convolution_eq gi hi, show 𝓕 h t = _ from conjugate_reflection g t,
    Complex.mul_conj, ← Complex.sq_norm]

/-- Testing against a dilate of φ gives translates of the same fixed kernel. -/
lemma scaled_averages {f : ℝ → ℝ}
    (hdec : ∀ φ : ℝ → ℂ, Continuous φ → HasCompactSupport φ → Integrable (𝓕 φ) →
      Tendsto (fun x : ℝ => ∫ t, (f t : ℂ) * 𝓕 φ (t-x)) atTop (𝓝 0))
    {φ : ℝ → ℂ} {k : ℝ → ℝ} (hc : Continuous φ) (hs : HasCompactSupport φ)
    (hi : Integrable k) (hk : ∀ t, 𝓕 φ t = (k t : ℂ)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x : ℝ => ∫ t, f (x + a*t) * k t) atTop (𝓝 0) := by
  let ψ := fun t => φ (a*t)
  have hψ : HasCompactSupport ψ := hs.comp_homeomorph (Homeomorph.mulLeft₀ a ha.ne')
  have hψ' (ξ : ℝ) : 𝓕 ψ ξ = a⁻¹ • (k (ξ/a) : ℂ) := by
    rw [← hk, Real.fourier_real_eq, Real.fourier_real_eq, ← abs_of_pos (inv_pos.mpr ha),
      ← Measure.integral_comp_mul_left]
    apply integral_congr_ae
    filter_upwards with t
    rw [show a*t*(ξ/a) = t*ξ by field_simp]
  have hψi : Integrable (𝓕 ψ) := by
    rw [funext hψ']
    exact (hi.comp_div ha.ne').ofReal.smul a⁻¹
  have hh := hdec ψ (by unfold ψ; fun_prop) hψ hψi
  have hshift (x : ℝ) : (∫ t, (f t : ℂ) * 𝓕 ψ (t-x)) =
      Complex.ofReal (∫ t, f (x + a*t) * k t) := by
    rw [← integral_add_left_eq_self _ x]
    simp only [add_sub_cancel_left, hψ', Complex.real_smul, ← Complex.ofReal_mul, integral_complex_ofReal]
    simp_rw [mul_left_comm (f _) a⁻¹, integral_const_mul]
    congr 1
    have h := Measure.integral_comp_mul_left (fun t => f (x+t) * k (t/a)) a
    rw [abs_of_pos (inv_pos.mpr ha), smul_eq_mul] at h
    simpa only [mul_div_cancel_left₀ _ ha.ne'] using h.symm
  simp only [hshift] at hh
  simpa [Function.comp_def] using (Complex.continuous_re.tendsto _).comp hh

end Erdos490.Primes

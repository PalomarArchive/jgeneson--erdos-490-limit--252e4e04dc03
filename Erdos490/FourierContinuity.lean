module

public import Erdos490.Fourier
public import Erdos490.FourierDecay
public import Erdos490.FourierDensity

/-!
# Equicontinuity for the color with infinitely many dyadic majorities

Choose the cutoff first, using enough intervals above it to neglect the
event of no large jump. Choose finitely many further intervals below the
cutoff to suppress high frequencies. Finally choose the translation size.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped ENNReal

namespace Erdos490.Color

variable (c : Color)

/-- Given the threshold σ, the density l comes from the nonempty
large-jump configurations. Omitting the empty configuration costs at
most its probability at each point of the completion function. -/
theorem approximate_q {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1) :
    ∃ l : ℝ → ℝ, Measurable l ∧ Integrable l ∧ (∀ t, |l t| ≤ 1/σ) ∧
      (∫ t, |l t|) ≤ 1 ∧
      ∀ x : ℝ, |c.q x - smoothedTest c.b l (jumpLaw (c.intensity 0 σ)) x| ≤
        exp (-(∫ u in Ioc σ 1, c.b u / u)) := by
  obtain ⟨l, hlm, hli, hl₁, hl₂, he⟩ := c.density_above hσ
  have habs (u : ℝ) : |l u| = l u := abs_of_nonneg (hl₁ u).1
  refine ⟨l, hlm, hli, fun u ↦ (habs u).trans_le (hl₁ u).2, by simpa only [habs], ?_⟩
  intro x
  let ρ := jumpLaw (c.intensity 0 σ)
  let m := exp (-(∫ u in Ioc σ 1, c.b u / u))
  have hm : 0 ≤ m := (exp_pos _).le
  have hlaw : c.law = ENNReal.ofReal m • ρ +
      volume.withDensity (fun t ↦ ENNReal.ofReal (completed l ρ t)) := by
    unfold law
    rw [c.intensity_split hσ.le hσ', jumpLaw_add, he, Measure.conv_add,
      Measure.conv_smul_right, Measure.conv_dirac_zero, conv_density hlm hl₁]
  have hi : Integrable (fun t ↦ c.b (x-t)) c.law :=
    Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1 (Eventually.of_forall (fun t ↦ c.abs_le_one (x-t)))
  rw [hlaw] at hi
  have hn (t : ℝ) : 0 ≤ completed l ρ t := integral_nonneg (fun y ↦ (hl₁ (t-y)).1)
  have hq : c.q x = m * completed c.b ρ x + smoothedTest c.b l ρ x := by
    unfold q
    rw [hlaw, completed]
    rw [integral_add_measure hi.left_of_add_measure hi.right_of_add_measure,
      integral_smul_measure, ENNReal.toReal_ofReal hm, smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul
        (completed_measurable hlm).ennreal_ofReal (by simp)]
    rw [completed]
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [ENNReal.toReal_ofReal (hn t), smul_eq_mul, mul_comm]
    rfl
  have hp := completed_range (μ := ρ) c.bounds x
  rw [hq, add_sub_cancel_right, abs_of_nonneg (mul_nonneg hm hp.1)]
  exact mul_le_of_le_one_right hm hp.2

private lemma scale_choices {ε σ T : ℝ} (hσ : 0 < σ) (hT : 0 ≤ T)
    {h : ℝ} (hh : |h| ≤ ε / (2 * (T+1) * √(1/σ))) :
    2 * (ε/8) + (T * |h| + 2 * (ε / (8 * √(1/σ)))) * √(1/σ) ≤ ε := by
  have h₁ := (le_div_iff₀ (by positivity : 0 < 2 * (T+1) * √(1/σ))).mp hh
  have h₂ : ε / (8 * √(1/σ)) * (8 * √(1/σ)) = ε :=
    div_mul_cancel₀ ε (by positivity)
  have h₃ : 0 ≤ |h| * √(1/σ) := by positivity
  linarith

/-- Lemma 10. For every sequence of color functions eventually occupying
half of each of infinitely many fixed dyadic intervals, the completion
probabilities are asymptotically equicontinuous on the whole line. -/
theorem continuity_estimate (c : ℕ → Color) (hd : (occupied fun j ↦ (c j).b).Infinite)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ x y : ℝ, |x-y| ≤ δ →
      |(c j).q x - (c j).q y| ≤ ε := by
  have hb := fun j ↦ (c j).bounds
  have hi := fun j ↦ (c j).integrable
  obtain ⟨σ, hσ, hσ', hm⟩ := cutoff_mass hd hb hi (by positivity : 0 < ε/8)
  obtain ⟨T, hT, ht⟩ := fourier_tail hd hb hi hσ (by positivity : 0 < ε / (8 * √(1/σ)))
  refine ⟨ε / (2 * (T+1) * √(1/σ)), by positivity, ?_⟩
  filter_upwards [hm, ht] with j hj htail
  intro x y hxy
  obtain ⟨l, hlm, hli, hl₁, hl₂, hq⟩ := (c j).approximate_q hσ hσ'
  have hs : ∀ w : ℝ, T ≤ |w| →
      ‖charFun (jumpLaw ((c j).intensity 0 σ)) w‖ ≤ ε / (8 * √(1/σ)) := by
    intro w hw
    rw [(c j).charFun_small]
    exact htail w hw ((c j).integrable_weight_loss w).integrableOn
  have h := uniform_translation (q := (c j).q) (c j).meas (hi j) (c j).abs_le_one
    (c j).integral_le hli hlm hl₁ hl₂ hT (by positivity : 0 ≤ ε / (8 * √(1/σ)))
    hs (fun z ↦ (hq z).trans hj) y (x-y)
  rw [add_sub_cancel] at h
  exact h.trans (scale_choices hσ hT hxy)

end Erdos490.Color

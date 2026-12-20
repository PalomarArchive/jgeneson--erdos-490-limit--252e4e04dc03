module

public import Erdos490.FourierDensity

/-!
# Recovering a completion probability

The weighted law cancels the factor 1/u in the jump intensity. The error
from inserting this weight in the original convolution at one is controlled
by the tail of the small shift. This is the estimate in Section 4.3.
-/

@[expose] public section

open MeasureTheory Filter Real Set

namespace Erdos490.Color

variable (c : Color)

/-- Integrate the law weighted by the size of the sum, then reflect at 1. -/
theorem completion_identity (w : ℝ → ℝ) :
    (∫ y : ℝ, w y * c.q (1-y)) =
    ∫ x, (x ⊔ 0) * w (1-x) ∂c.law := by
  have h : Measurable c.q := completed_measurable c.meas
  have e := congrArg (fun μ : Measure ℝ => ∫ x, w (1-x) ∂μ) c.weighted_law
  change (∫ x, w (1-x) ∂c.law.withDensity ENNReal.ofReal) =
    ∫ x, w (1-x) ∂volume.withDensity (fun x => ENNReal.ofReal (c.q x)) at e
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    integral_withDensity_eq_integral_toReal_smul h.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at e
  simp only [smul_eq_mul, ENNReal.toReal_ofReal',
    max_eq_left (c.q_mem _).1] at e
  rw [← integral_sub_left_eq_self (fun y : ℝ => w y * c.q (1-y)) volume 1]
  simp only [sub_sub_cancel]
  refine Eq.trans ?_ e.symm
  exact integral_congr_ae (Eventually.of_forall fun x => by
    simp [mul_comm])

/-- The absolute error is bounded pointwise before taking expectations.
Here D bounds the density beyond η. -/
theorem completion_bounds {w : ℝ → ℝ} (hw : Measurable w)
    (hw₀ : ∀ t, 0 ≤ w t) {L : ℝ} (hw₁ : ∀ t, w t ≤ L)
    (hoff : ∀ t, t < 0 → w t = 0) {η D : ℝ} (hη : 0 ≤ η) (hD : 0 ≤ D)
    (ht : ∀ t, η ≤ t → w t ≤ D) :
    (1-η) * (∫ x, w (1-x) ∂c.law) - D ≤ (∫ t, w t * c.q (1-t)) ∧
    (∫ t, w t * c.q (1-t)) ≤ ∫ x, w (1-x) ∂c.law := by
  rw [c.completion_identity]
  have hm : Measurable (fun x : ℝ => w (1-x)) := hw.comp (measurable_const.sub measurable_id)
  have hi : Integrable (fun x => w (1-x)) c.law :=
    Integrable.of_bound hm.aestronglyMeasurable L (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hw₀ _)]
      exact hw₁ _)
  have upper (x : ℝ) : (x ⊔ 0) * w (1-x) ≤ w (1-x) := by
    by_cases hx : 1 < x
    · simp [hoff _ (sub_neg.mpr hx)]
    exact mul_le_of_le_one_left (hw₀ _) (sup_le (le_of_not_gt hx) zero_le_one)
  have hj : Integrable (fun x => (x ⊔ 0) * w (1-x)) c.law :=
    Integrable.of_bound (by fun_prop) L (Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg le_sup_right (hw₀ _))]
      exact (upper x).trans (hw₁ _))
  refine ⟨?_, integral_mono hj hi upper⟩
  have hl : (∫ x, (1-η) * w (1-x) - D ∂c.law) ≤
      ∫ x, (x ⊔ 0) * w (1-x) ∂c.law := by
    apply integral_mono ((hi.const_mul _).sub (integrable_const _)) hj
    intro x
    change (1-η) * w (1-x) - D ≤ (x ⊔ 0) * w (1-x)
    by_cases hx : η ≤ 1-x
    · have hh := mul_nonneg (show (0 : ℝ) ≤ x ⊔ 0 from le_sup_right) (hw₀ (1-x))
      nlinarith [ht _ hx, mul_nonneg hη (hw₀ (1-x))]
    · exact (sub_le_self _ hD).trans (mul_le_mul_of_nonneg_right
        (le_trans (by linarith : 1-η ≤ x) le_sup_left) (hw₀ _))
  rw [integral_sub (hi.const_mul _) (integrable_const _), integral_const_mul] at hl
  simpa using hl

end Erdos490.Color

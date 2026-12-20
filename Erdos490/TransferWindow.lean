module

public import Erdos490.Completion
public import Erdos490.FibersGeometric

/-!
# Two targets from one weighted average

A small tail of the shift density bounds the cost of restricting the
target to a short interval ending at one. The two inequalities may use
different points of that interval.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Real Filter

namespace Erdos490.Color

private lemma average_le {w f : ℝ → ℝ} {δ η z : ℝ}
    (hδ : 0 < δ) (he : δ ≤ η)
    (hi : Integrable w) (hw : ∀ t, 0 ≤ w t)
    (hoff : ∀ t, t < 0 → w t = 0) (hm : (∫ t, w t) = 1)
    (ht : ∀ t, δ ≤ t → w t ≤ δ * exp (-t))
    (hf : ∀ t, f t ∈ Icc (0:ℝ) 1)
    (hfi : Integrable (fun t => w t * f (1-t)))
    (hz : ∀ t ∈ Icc (1-η) (1:ℝ), f t ≤ z) :
    (∫ t, w t * f (1-t)) ≤ z + δ := by
  have hz₀ := (hf 1).1.trans (hz 1 ⟨by linarith,le_rfl⟩)
  let g := (Ioi (0:ℝ)).indicator (fun t => exp (-t))
  have hg : Integrable g :=
    (integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi
  have hg₁ : (∫ t, g t) = 1 := by
    unfold g
    rw [integral_indicator measurableSet_Ioi, integral_exp_neg_Ioi]
    simp
  have hpt (t : ℝ) : w t * f (1-t) ≤ w t * z + δ * g t := by
    have hn : 0 ≤ δ * g t :=
      mul_nonneg hδ.le (indicator_nonneg (fun _ _ => (exp_pos _).le) t)
    rcases lt_or_ge t 0 with h | h
    · simp [hoff _ h, hn]
    rcases lt_or_ge t δ with h' | h'
    · exact (mul_le_mul_of_nonneg_left (hz _ ⟨by linarith, by linarith⟩) (hw t)).trans
        (le_add_of_nonneg_right hn)
    have hg' : g t = exp (-t) :=
      indicator_of_mem (show t ∈ Ioi (0:ℝ) from hδ.trans_le h') _
    rw [hg']
    exact ((mul_le_of_le_one_right (hw t) (hf _).2).trans (ht _ h')).trans
      (le_add_of_nonneg_left (mul_nonneg (hw t) hz₀))
  calc
    _ ≤ ∫ t, w t * z + δ * g t :=
      integral_mono hfi ((hi.mul_const z).add (hg.const_mul δ)) hpt
    _ = _ := by
      rw [integral_add (hi.mul_const _) (hg.const_mul _), integral_mul_const, hm,
        integral_const_mul, hg₁, mul_one, one_mul]

/-- The actual density value H can be estimated on either side by a
completion probability at a target in the window. -/
theorem targets (c : Color) {w : ℝ → ℝ} (hw : Measurable w) (hw₀ : ∀ t, 0 ≤ w t)
    {L : ℝ} (hw₁ : ∀ t, w t ≤ L) (hoff : ∀ t, t < 0 → w t = 0)
    (hm : (∫ t, w t) = 1)
    {η δ H : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/4) (he : 6*δ ≤ η)
    (ht : ∀ t, δ ≤ t → w t ≤ δ * exp (-t))
    (hh : |H - (∫ x, w (1-x) ∂c.law)| ≤ δ) :
    (∃ t ∈ Icc (1-η) (1:ℝ), H ≤ c.q t + η) ∧
      ∃ t ∈ Icc (1-η) (1:ℝ), c.q t ≤ H + η := by
  have hi : Integrable w := by
    by_contra h
    exact zero_ne_one ((integral_undef h).symm.trans hm)
  have hq : Measurable c.q := completed_measurable c.meas
  have hfi : Integrable (fun t => w t * c.q (1-t)) := by
    refine hi.mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hw₀ t) (c.q_mem _).1)]
    exact mul_le_of_le_one_right (hw₀ t) (c.q_mem _).2
  have hsup : ∀ t, δ ≤ t → w t ≤ δ := fun t h => (ht t h).trans
    (mul_le_of_le_one_right hδ.le (exp_le_one_iff.mpr (by linarith)))
  obtain ⟨hl,hu⟩ := c.completion_bounds hw hw₀ hw₁ hoff hδ.le hδ.le hsup
  have h1 : (∫ t, w t * c.q (1-t)) ≤ 1 := by
    apply le_trans _ hm.le
    exact integral_mono hfi hi fun t => mul_le_of_le_one_right (hw₀ t) (c.q_mem _).2
  have h2 : (∫ x, w (1-x) ∂c.law) ≤ 2 := by
    by_contra! h
    nlinarith only [hl,h1,hd,h]
  rw [abs_le] at hh
  constructor
  · by_contra! h
    have h₀ := average_le (η := η) (z := H-η) hδ (by linarith) hi hw₀ hoff hm ht
      c.q_mem hfi (fun t hₜ => by linarith [h t hₜ])
    nlinarith only [h₀, hl, hh.2, he, hδ, mul_le_mul_of_nonneg_left h2 hδ.le]
  · by_contra! h
    have hc : Integrable (fun t => w t * (1 - c.q (1-t))) := by
      simp only [mul_sub,mul_one]
      exact hi.sub hfi
    have h₀ := average_le (η := η) (z := 1-(H+η)) (f := fun t => 1-c.q t)
      hδ (by linarith) hi hw₀ hoff hm ht
      (fun t => ⟨sub_nonneg.mpr (c.q_mem _).2,sub_le_self _ (c.q_mem _).1⟩)
      hc (fun t hₜ => by linarith [h t hₜ])
    simp only [mul_sub,mul_one] at h₀
    rw [integral_sub hi hfi,hm] at h₀
    linarith [hh.1]

theorem mixed_targets (c : Color) (K : ℕ) (R : ℚ → Bool) (i : Bool)
    {S : Finset ℕ} (hS : ∀ p ∈ S, Nat.Prime p) {L : ℝ} (hL : 0 < L)
    {η δ H : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1/4) (he : 6*δ ≤ η)
    (ht : ∀ t, δ ≤ t → mixedDensity S K R i L t ≤ δ * exp (-t))
    (hh : |H - (∫ x, mixedDensity S K R i L (1-x) ∂c.law)| ≤ δ) :
    (∃ t ∈ Icc (1-η) (1:ℝ), H ≤ c.q t + η) ∧
      ∃ t ∈ Icc (1-η) (1:ℝ), c.q t ≤ H + η := by
  apply c.targets (mixedDensity_measurable K R i S L)
    (mixedDensity_nonneg K R i hS hL) (mixedDensity_le K R i hS hL) _
    (mixedDensity_integral K R i hS hL) hδ hd he ht hh
  intro t h
  rw [mixedDensity, mixedProfile_zero_of_neg K R i S (mul_neg_of_pos_of_neg hL h), mul_zero]

end Erdos490.Color

module

public import Erdos490.FourierDilation
public import Erdos490.TransferInput

/-!
# Moving a target to one

Dilating a finite union preserves its endpoint convention. For the other
color we need an estimate after adding an independent, nonnegative shift.
-/

@[expose] public section
noncomputable section

open Real MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Erdos490

private lemma mem_scaled {a s x : ℝ} (hs : 0 < s) (F : Finset (ℝ × ℝ)) :
    x ∈ intervals (F.image fun p => (max a p.1 / s, min 1 (p.2 / s))) ↔
    x ≤ 1 ∧ a/s < x ∧ s*x ∈ intervals F := by
  classical
  simp only [intervals, mem_iUnion, Finset.mem_image, exists_prop, mem_Ioc]
  constructor
  · rintro ⟨p, ⟨u, hu, rfl⟩, hl, hr⟩
    rw [div_lt_iff₀ hs, max_lt_iff, mul_comm] at hl
    rw [le_min_iff, le_div_iff₀ hs, mul_comm] at hr
    exact ⟨hr.1, (div_lt_iff₀ hs).mpr (mul_comm x s ▸ hl.1), u, hu, hl.2, hr.2⟩
  · rintro ⟨hx, ha, p, hp, hl, hr⟩
    refine ⟨_, ⟨p, hp, rfl⟩, ?_, ?_⟩
    · rw [div_lt_iff₀ hs, max_lt_iff, mul_comm]
      exact ⟨by rw [div_lt_iff₀ hs, mul_comm] at ha; exact ha, hl⟩
    · rw [le_min_iff, le_div_iff₀ hs, mul_comm]
      exact ⟨hx, hr⟩

namespace Color

theorem same_b {c d : Color} (h : c.b = d.b) : c = d := by
  cases c
  cases d
  congr

theorem dilate_intervals (c : Color) {a s : ℝ} (ha : 0 < a) (hs : 0 < s)
    (hoff : ∀ u, u ≤ a → c.b u = 0)
    (hf : ∃ F, c.b = (intervals F).indicator (fun _ => (1:ℝ))) :
    ∃ T, intervals T ⊆ Ioc (a/s) 1 ∧
        (c.dilate ha hs hoff).b = (intervals T).indicator (fun _ => (1:ℝ)) := by
  classical
  obtain ⟨F,hF⟩ := hf
  refine ⟨F.image (fun p => (max a p.1 / s, min 1 (p.2 / s))), ?_, ?_⟩
  · intro x hx
    rw [mem_scaled hs] at hx
    exact ⟨hx.2.1, hx.1⟩
  ext x
  by_cases hx : x ≤ 1
  · rw [c.dilate_b ha hs hoff x hx]
    by_cases hu : a/s < x
    · simp only [hF, indicator, mem_scaled hs, hx, hu, true_and]
    · have hl := (le_div_iff₀ hs).mp (le_of_not_gt hu)
      rw [mul_comm] at hl
      rw [hoff _ hl, indicator_of_notMem (by simp [mem_scaled hs,hu])]
  · rw [(c.dilate ha hs hoff).off x (fun h => hx h.2),
      indicator_of_notMem (by simp [mem_scaled hs,hx])]

theorem extra_interval {a d : ℝ} (ha : 0 < a) (hd : d ≤ 1) :
    ∃ e : Color, e.b = (Ioc a d).indicator (fun _ => (1:ℝ)) ∧ (∫ u, e.b u) ≤ (d - a) ⊔ 0 := by
  refine ⟨Color.ofSet (Ioc a d) measurableSet_Ioc ha (fun _ h => ⟨h.1,h.2.trans hd⟩), rfl, ?_⟩
  change (∫ u, (Ioc a d).indicator (fun _ => (1:ℝ)) u) ≤ _
  rw [integral_indicator measurableSet_Ioc, setIntegral_const, smul_eq_mul, mul_one]
  rcases le_total a d with h|h
  · rw [Real.volume_real_Ioc_of_le h]
    exact le_sup_left
  · rw [Ioc_eq_empty_of_le h]
    simp

private lemma shifted_close {s t z δ y : ℝ} (hs : s ∈ Icc (1-δ) (1:ℝ))
    (ht : t ∈ Icc (1-δ) (1:ℝ)) (hz : z ∈ Icc (1-δ) (1:ℝ))
    (hs₀ : 0 < s) (hy : 0 ≤ y) (hy' : y < δ) :
    |z-s*(t-y)| ≤ 4*δ := by
  have h₁ := mul_le_of_le_one_left (show 0 ≤ 1-t+y by linarith [ht.2]) hs.2
  have h₂ := mul_nonneg hs₀.le (show 0 ≤ 1-t+y by linarith [ht.2])
  rw [abs_le]
  constructor <;> linarith [hs.1,hs.2,ht.1,hz.1,hz.2]

/-- The new blue probability dominates an old one up to the modulus of
continuity and the probability of a shift of size at least δ. -/
theorem blue_lower (b d e c : Color) {δ ε s t z : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε)
    (hs : s ∈ Icc (1-δ) (1:ℝ)) (hs₀ : 0 < s)
    (ht : t ∈ Icc (1-δ) (1:ℝ)) (hz : z ∈ Icc (1-δ) (1:ℝ))
    (hd : ∀ u, u ≤ 1 → d.b u = b.b (s*u))
    (hc : ∀ u, c.b u = d.b u + e.b u)
    (he : (∫ u, e.b u) ≤ ε * δ)
    (hcont : ∀ x y : ℝ, |x-y| ≤ 4*δ → |b.q x - b.q y| ≤ ε) :
    b.q z ≤ c.q t + 2*ε := by
  have htail : e.law.real (Ici δ) ≤ ε := by
    have h : e.law (Ici δ) ≤ ENNReal.ofReal ε := by
      refine (e.law_tail hδ).trans ?_
      rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hδ).ne' ENNReal.ofReal_ne_top, ← ENNReal.ofReal_mul hε.le]
      exact ENNReal.ofReal_le_ofReal he
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (ENNReal.toReal_ofReal hε.le)
  have hq : Measurable b.q := completed_measurable b.meas
  have hi : Integrable (fun y ↦ b.q (s*(t-y))) e.law := by
    apply Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
    filter_upwards with y
    rw [Real.norm_eq_abs, abs_of_nonneg (b.q_mem _).1]
    exact (b.q_mem _).2
  have hj : Integrable ((Ici δ).indicator (fun _ => (1:ℝ))) e.law :=
    (integrable_const _).indicator measurableSet_Ici
  have hi' : Integrable (fun y ↦ b.q (s*(t-y)) + ε) e.law := hi.add (integrable_const _)
  have hh : (∫ _y, b.q z ∂e.law) ≤
      ∫ y, b.q (s*(t-y)) + ε + (Ici δ).indicator (fun _ => (1:ℝ)) y ∂e.law := by
    apply integral_mono_ae (integrable_const _) (hi'.add hj)
    filter_upwards [e.law_support] with y hy
    simp only [Pi.add_apply]
    rcases lt_or_ge y δ with hy'|hy'
    · rw [indicator_of_notMem (show y ∉ Ici δ from hy'.not_ge)]
      linarith [(abs_le.mp (hcont _ _ (shifted_close hs ht hz hs₀ hy hy'))).2]
    · rw [indicator_of_mem (show y ∈ Ici δ from hy')]
      linarith [(b.q_mem z).2, (b.q_mem (s*(t-y))).1]
  rw [integral_add hi' hj, integral_add hi (integrable_const ε),
    integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one] at hh
  simp only [integral_const, probReal_univ, one_smul] at hh
  linarith [b.q_scale_extra d e c hs₀ hs.2 ht.2 hd hc]

end Color
end Erdos490

module

public import Erdos490.TransferShift

/-!
# Passing both colors to a larger size

The target chosen for red determines the scale. For blue, a uniform
modulus controls the error from changing the scale and adding a short
interval. The threshold for the new size can depend on the red intervals.
-/

@[expose] public section

noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology

namespace Erdos490

private lemma lower_color {a d s : ℝ} (hd : 0 < d) (hs : 0 < s) (hs' : s ≤ 1)
    (ha : a ≤ d/s) {B E C R : Color}
    (hoff : ∀ u, u ≤ d → B.b u = 0)
    (hcover : ∀ u, d < u → u ≤ 1 → R.b u + B.b u = 1)
    {T : Finset (ℝ × ℝ)} (hT : intervals T ⊆ Ioc (d/s) 1)
    (hR : ∀ u, u ≤ 1 → (intervals T).indicator (fun _ => (1:ℝ)) u = R.b (s*u))
    (he : E.b = (Ioc a (d/s)).indicator (fun _ => (1:ℝ)))
    (hc : C.b = (Ioc a 1 \ intervals T).indicator (fun _ => (1:ℝ))) :
    ∀ u, C.b u = (B.dilate hd hs hoff).b u + E.b u := by
  intro u
  by_cases hu : u ≤ 1
  · rw [hc, he, B.dilate_b hd hs hoff u hu]
    by_cases hx : d/s < u
    · have hdx := (div_lt_iff₀ hs).mp hx
      rw [mul_comm] at hdx
      have hua : u ∈ Ioc a (1:ℝ) := ⟨ha.trans_lt hx, hu⟩
      have h₁ := hcover _ hdx ((mul_le_of_le_one_right hs.le hu).trans hs')
      rw [← hR u hu] at h₁
      rw [indicator_of_notMem (show u ∉ Ioc a (d/s) from fun h => hx.not_ge h.2)]
      by_cases hxT : u ∈ intervals T
      · rw [indicator_of_mem hxT] at h₁
        rw [indicator_of_notMem (show u ∉ Ioc a (1:ℝ) \ intervals T from fun h => h.2 hxT)]
        linarith
      · rw [indicator_of_notMem hxT] at h₁
        rw [indicator_of_mem (show u ∈ Ioc a (1:ℝ) \ intervals T from ⟨hua,hxT⟩)]
        linarith
    · have hux := le_of_not_gt hx
      have hdx := (le_div_iff₀ hs).mp hux
      rw [mul_comm] at hdx
      have hnt : u ∉ intervals T := fun h => hx (hT h).1
      simp [indicator, mem_Ioc, hoff _ hdx, hu, hnt, hux]
  · have hout : u ∉ Ioc (0:ℝ) 1 := fun h => hu h.2
    rw [C.off _ hout, E.off _ hout, (B.dilate hd hs hoff).off _ hout, zero_add]

private theorem near_left (c : Color) {T : Finset (ℝ × ℝ)}
    (hc : c.b = (intervals T).indicator (fun _ => (1:ℝ)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t ∈ Icc (1-γ) (1:ℝ), c.q 1 ≤ c.q t + ε := by
  have h := c.q_intervals_left T Prod.fst Prod.snd hc 1
  obtain ⟨r,hr,h⟩ := Metric.continuousWithinAt_iff.mp h ε hε
  refine ⟨r/2, by positivity, ?_⟩
  intro t ht
  have ht' := h ht.2 (by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1,ht.2])
  rw [Real.dist_eq, abs_lt] at ht'
  linarith [ht'.1]

/-- Quantitative transfer for one old partition. The blue color is the
one other than r. Its continuity estimate must hold throughout the
chosen window. -/
theorem move_colors {a : ℕ → ℝ} {K N : ℕ} {P : ℕ → Bool} {R : ℚ → Bool}
    (ha : Tendsto a atTop (𝓝 0)) (ha' : ∀ᶠ X in atTop, 0 < a X)
    (rev : ReverseApprox a K)
    (r : Bool) (C : Bool → Color) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/2) (haN : 0 < a N) (haN' : 2*a N ≤ 1) (hsmall : 2*a N ≤ ε*δ)
    (hc : ∀ u, a N < u → u ≤ 1 → (C true).b u + (C false).b u = 1)
    (hC : ∀ i, (∀ u, u ≤ a N → (C i).b u = 0) ∧
        (∃ F, (C i).b = (intervals F).indicator (fun _ => (1:ℝ))) ∧
        ∃ t ∈ Icc (1-δ) (1:ℝ), colorDensity K N P R i 1 ≤ (C i).q t + ε)
    (hcont : ∀ x y : ℝ, |x-y| ≤ 4*δ → |(C (!r)).q x - (C (!r)).q y| ≤ ε) :
    ∀ᶠ X : ℕ in atTop, ∃ Q : ℕ → Bool, ∀ i,
      colorDensity K N P R i 1 ≤ colorDensity K X Q R i 1 + 4*ε := by
  obtain ⟨hr₀,hr₁,s,hs,hr⟩ := hC r
  obtain ⟨hb₀,_,z,hz,hb⟩ := hC (!r)
  have hs₀ : 0 < s := by linarith [hs.1]
  have had : a N / s ≤ 2*a N := (div_le_iff₀ hs₀).mpr (by
    nlinarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ s by linarith [hs.1]) haN.le])
  have had' : 0 < a N / s := by positivity
  let D := (C r).dilate haN hs₀ hr₀
  obtain ⟨T,hT,hD⟩ := (C r).dilate_intervals haN hs₀ hr₀ hr₁
  obtain ⟨γ,hγ,hclose⟩ := near_left D hD hε
  let η := min γ (min ε δ)
  have hη : 0 < η := by unfold η; positivity
  have hηγ : η ≤ γ := min_le_left _ _
  have hηε : η ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_right _ _)
  filter_upwards [ha', ha.eventually (gt_mem_nhds had'), rev η hη R r T _ had' hT]
    with X hX hX' hnew
  obtain ⟨Q,U,hur,hub,hU⟩ := hnew
  refine ⟨Q, ?_⟩
  intro i
  rcases show i = r ∨ i = (!r) by cases i <;> cases r <;> decide with rfl|rfl
  · obtain ⟨t,ht,hq⟩ := hU i
    have hscale := (C i).q_scale_le D hs₀ hs.2 (le_refl 1) ((C i).dilate_b haN hs₀ hr₀)
    rw [mul_one] at hscale
    have eq : U i = D := Color.same_b (hur.trans hD.symm)
    rw [eq] at hq
    linarith [hclose t ⟨by linarith [ht.1],ht.2⟩]
  · obtain ⟨t,ht,hq⟩ := hU (!r)
    obtain ⟨E,he,he'⟩ := Color.extra_interval hX (had.trans haN')
    have hcov : ∀ u, a N < u → u ≤ 1 → (C r).b u + (C (!r)).b u = 1 := by
      cases r
      · intro u hu hu'
        exact (add_comm _ _).trans (hc u hu hu')
      · exact hc
    have hred (u : ℝ) (hu : u ≤ 1) :
        (intervals T).indicator (fun _ => (1:ℝ)) u = (C r).b (s*u) := by
      rw [← hD]
      exact (C r).dilate_b haN hs₀ hr₀ u hu
    have he'' : (∫ u, E.b u) ≤ ε * δ :=
      he'.trans (sup_le (by linarith) (by positivity))
    have hblue := (C (!r)).blue_lower _ E (U (!r)) hδ hε hs hs₀
      (show t ∈ Icc (1-δ) (1:ℝ) from ⟨by linarith [ht.1],ht.2⟩) hz
      ((C (!r)).dilate_b haN hs₀ hb₀)
      (lower_color haN hs₀ hs.2 (le_of_lt hX') hb₀ hcov hT hred he hub) he'' hcont
    linarith

end Erdos490

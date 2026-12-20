module

public import Erdos490.PrimesTauberianKernel

/-!
# A one-sided Tauberian argument

A positive excursion persists to its right, and a negative excursion
persists to its left. Translate a narrow averaging kernel into that
interval. The part in the interval then outweighs both tails.
-/

@[expose] public section
noncomputable section

open Filter Set Real MeasureTheory FourierTransform Topology

namespace Erdos490.Primes

private lemma positive_minorant {k : ℝ → ℝ}
    (kc : Continuous k) (ki : Integrable k) (kn : ∀ t, 0 ≤ k t)
    (kp : 0 < (∫ t, k t)) {C ε : ℝ} (hc : 0 ≤ C) (he : 0 < ε) :
    ∃ (a : ℝ) (g : ℝ → ℝ), 0 < a ∧ Integrable g ∧ 0 < (∫ t, g t) ∧
      ∀ t y, -C ≤ y → (|a*t| ≤ ε/4 → ε/2 ≤ y) → g t ≤ y * k t := by
  let G (a t : ℝ) := if |a*t| ≤ ε/4 then ε/2 * k t else -C * k t
  have gm (a : ℝ) : Measurable (G a) := by
    unfold G
    exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
      (by fun_prop) (by fun_prop)
  have gb (a t : ℝ) : ‖G a t‖ ≤ (ε/2+C) * k t := by
    unfold G
    split <;> rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kn t)] <;>
      apply mul_le_mul_of_nonneg_right _ (kn t)
    · rw [abs_of_pos (by positivity)]
      linarith
    · rw [abs_neg,abs_of_nonneg hc]
      linarith
  have hlim : Tendsto (fun a => ∫ t, G a t) (𝓝[>] (0:ℝ)) (𝓝 (∫ t, ε/2 * k t)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ (Eventually.of_forall
      fun a => (gm a).aestronglyMeasurable)
      (Eventually.of_forall fun a => Eventually.of_forall (gb a)) (ki.const_mul _)
    filter_upwards with t
    have htt : Tendsto (fun a : ℝ => |a*t|) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun a : ℝ => |a*t|) := by fun_prop
      simpa using (hc.continuousWithinAt (x := 0) (s := Ioi (0:ℝ))).tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [htt.eventually (gt_mem_nhds (show 0 < ε/4 by positivity))] with a ha
    exact (ite_eq_left ha.le).symm
  have hpos : 0 < (∫ t, ε/2 * k t) := by rw [integral_const_mul]; positivity
  obtain ⟨a,ha,hG⟩ := ((eventually_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)).and (hlim.eventually (lt_mem_nhds hpos))).exists
  refine ⟨a,G a,ha,(ki.const_mul _).mono' (gm a).aestronglyMeasurable
    (Eventually.of_forall (gb a)),hG,?_⟩
  intro t y hy hy'
  unfold G
  split
  · exact mul_le_mul_of_nonneg_right (hy' ‹_›) (kn t)
  · exact mul_le_mul_of_nonneg_right hy (kn t)

/-- Decay of all band-limited averages forces decay of a bounded,
slowly decreasing function. -/
theorem tauberian {f : ℝ → ℝ} {C : ℝ} (hm : Measurable f)
    (hb : ∀ x, |f x| ≤ C)
    (hslow : ∀ x y, 0 ≤ x → x ≤ y → f x - (y - x) ≤ f y)
    (hdec : ∀ φ : ℝ → ℂ, Continuous φ → HasCompactSupport φ → Integrable (𝓕 φ) →
      Tendsto (fun x : ℝ => ∫ t, (f t : ℂ) * 𝓕 φ (t-x)) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨φ,k,hc,hs,kc,ki,kn,kp,hk⟩ := averaging_kernel
  obtain ⟨a,g,ha,gi,gp,hg⟩ :=
    positive_minorant kc ki kn kp ((abs_nonneg _).trans (hb 0)) he
  let F (x t : ℝ) := f (x + a*t) * k t
  have fi (x : ℝ) : Integrable (F x) := by
    have fm : Measurable (F x) := (hm.comp (by fun_prop : Measurable (fun t : ℝ => x + a*t))).mul kc.measurable
    refine (ki.const_mul C).mono' fm.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    unfold F
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (kn t)]
    exact mul_le_mul_of_nonneg_right (hb _) (kn t)
  have ht : Tendsto (fun x => ∫ t, F x t) atTop (𝓝 0) :=
    scaled_averages hdec hc hs ki hk ha
  have right : Tendsto (fun x : ℝ => x + ε/4) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [eventually_ge_atTop (z-ε/4)] with x hx
    linarith
  have left : Tendsto (fun x : ℝ => x - ε/4) atTop atTop := by
    refine tendsto_atTop.2 fun z => ?_
    filter_upwards [eventually_ge_atTop (z+ε/4)] with x hx
    linarith
  filter_upwards [eventually_ge_atTop ε, right.eventually (ht.eventually (gt_mem_nhds gp)),
    left.eventually (ht.eventually (lt_mem_nhds (neg_neg_of_pos gp)))] with x hx hright hleft
  rw [Real.dist_eq, sub_zero, abs_lt]
  constructor
  · by_contra! h
    have hm : (∫ t, g t) ≤ (∫ t, -F (x-ε/4) t) := by
      apply integral_mono gi (fi _).neg
      intro t
      unfold F
      rw [Pi.neg_apply, ← neg_mul]
      apply hg t _ (neg_le_neg (abs_le.mp (hb _)).2)
      intro hu
      obtain ⟨u,v⟩ := abs_le.mp hu
      linarith [hslow (x-ε/4+a*t) x (by linarith) (by linarith)]
    rw [integral_neg] at hm
    linarith
  · by_contra! h
    apply hright.not_ge
    apply integral_mono gi (fi _)
    intro t
    apply hg t _ (abs_le.mp (hb _)).1
    intro hu
    obtain ⟨u,v⟩ := abs_le.mp hu
    linarith [hslow x (x+ε/4+a*t) (by linarith) (by linarith)]

end Erdos490.Primes

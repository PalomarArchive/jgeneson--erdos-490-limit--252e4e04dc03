module

public import Mathlib

/-!
# Integrating a function of bounded variation against two probability laws

We use the Jordan decomposition and the layer cake formula. Every superlevel
set of a decreasing function on the real line is a lower set. Treating open
and closed lower rays separately keeps the values at atoms.
-/

@[expose] public section

namespace Erdos490
open MeasureTheory Real Set Filter Topology
open scoped ENNReal
noncomputable section

private lemma lowerSet_real_sub_le {μ η : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure η] {D : ℝ} (h : ∀ t, |μ.real (Iic t) - η.real (Iic t)| ≤ D)
    {A : Set ℝ} (hA : IsLowerSet A) : |μ.real A - η.real A| ≤ D := by
  have hD := (abs_nonneg _).trans (h 0)
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simpa using hD
  by_cases hb : BddAbove A
  · by_cases ha : sSup A ∈ A
    · have he : A = Iic (sSup A) :=
        Set.ext fun _ ↦ ⟨fun hx ↦ le_csSup hb hx, fun hx ↦ hA hx ha⟩
      rw [he]
      exact h _
    have he : A = Iio (sSup A) := by
      ext x
      refine ⟨fun hx ↦ (le_csSup hb hx).lt_of_ne (fun he ↦ ha (he ▸ hx)), fun hx ↦ ?_⟩
      obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne hx
      exact hA hxy.le hy
    obtain ⟨u, hmono, hu, ht⟩ := exists_seq_strictMono_tendsto (sSup A)
    have hlim (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
        Tendsto (fun n ↦ ρ.real (Iic (u n))) atTop (𝓝 (ρ.real A)) := by
      rw [he, ← iUnion_Iic_eq_Iio_of_lt_of_tendsto hu ht]
      exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
        (tendsto_measure_iUnion_atTop (monotone_Iic.comp hmono.monotone))
    exact le_of_tendsto ((hlim μ).sub (hlim η)).abs (Eventually.of_forall fun n ↦ h (u n))
  · have he : A = univ := by
      apply eq_univ_of_forall
      intro x
      obtain ⟨y, hy, hxy⟩ := not_bddAbove_iff.mp hb x
      exact hA hxy.le hy
    simpa [he] using hD

private lemma level_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] (g : ℝ → ℝ) (M : ℝ) :
    Integrable (fun t ↦ μ.real {x | t ≤ g x}) (volume.restrict (Ioc 0 M)) := by
  have hm : Antitone (fun t ↦ μ.real {x | t ≤ g x}) :=
    fun _ _ h ↦ measureReal_mono fun _ hx ↦ h.trans hx
  apply Integrable.of_bound hm.measurable.aestronglyMeasurable (μ.real univ)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (subset_univ _)

private lemma anti_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ} {M : ℝ}
    (hg : Antitone g) (hb : ∀ x, g x ∈ Icc 0 M) : Integrable g μ :=
  Integrable.of_bound hg.measurable.aestronglyMeasurable M (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hb x).1]
    exact (hb x).2)

private lemma anti_integral_sub_le {μ η : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure η] {D : ℝ} (h : ∀ t, |μ.real (Iic t) - η.real (Iic t)| ≤ D)
    {g : ℝ → ℝ} {M : ℝ} (hg : Antitone g) (hb : ∀ x, g x ∈ Icc 0 M) :
    |(∫ x, g x ∂μ) - ∫ x, g x ∂η| ≤ D * M := by
  have he (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :=
    (anti_integrable ρ hg hb).integral_eq_integral_Ioc_meas_le (M := M)
      (Eventually.of_forall fun x ↦ (hb x).1) (Eventually.of_forall fun x ↦ (hb x).2)
  rw [he, he, ← integral_sub (level_integrable μ g M) (level_integrable η g M),
    ← Real.norm_eq_abs]
  have hM : 0 ≤ M := (hb 0).1.trans (hb 0).2
  refine (norm_integral_le_of_norm_le_const (C := D) ?_).trans_eq ?_
  · filter_upwards with t
    rw [Real.norm_eq_abs]
    exact lowerSet_real_sub_le h (fun _ _ hxy hx ↦ le_trans hx (hg hxy))
  · rw [measureReal_restrict_apply_univ, Real.volume_real_Ioc, sub_zero, max_eq_left hM]


/-- The increasing parts can be translated to have lower endpoint zero.
The sum of their ranges then costs at most the variation. -/
private lemma bounded_jordan {f : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V)
    (hf : eVariationOn f univ ≤ ENNReal.ofReal V) :
    ∃ (p q : ℝ → ℝ) (C M : ℝ), Monotone p ∧ Monotone q ∧
      (∀ x, p x ∈ Icc 0 M) ∧ (∀ x, q x ∈ Icc 0 (V - M)) ∧
      (∀ x, f x = p x - q x + C) := by
  have hfin : BoundedVariationOn f univ := ne_of_lt (hf.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨p, q, hp', hq', he, hv⟩ :=
    hfin.locallyBoundedVariationOn.exists_monotoneOn_sub_monotoneOn'
  have hp := monotoneOn_univ.mp hp'
  have hq := monotoneOn_univ.mp hq'
  have hv' (x y : ℝ) : p y - p x + (q y - q x) ≤ V := by
    rw [hv x (mem_univ x) y (mem_univ y)]
    exact (le_abs_self _).trans ((variationOnFromTo.abs_le_eVariationOn hfin).trans
      (ENNReal.toReal_le_of_le_ofReal hV hf))
  have hd (x y z w : ℝ) : p x - p z + (q y - q w) ≤ V := by
    refine le_trans ?_ (hv' (min z w) (max x y))
    exact add_le_add (sub_le_sub (hp (le_max_left _ _)) (hp (min_le_left _ _)))
      (sub_le_sub (hq (le_max_right _ _)) (hq (min_le_right _ _)))
  have hpb : BddBelow (range p) := by
    refine ⟨p 0 - V, ?_⟩
    rintro _ ⟨z, rfl⟩
    linarith only [hd 0 0 z 0]
  have hqb : BddBelow (range q) := by
    refine ⟨q 0 - V, ?_⟩
    rintro _ ⟨w, rfl⟩
    linarith only [hd 0 0 0 w]
  have hsum (x y : ℝ) : p x - iInf p + (q y - iInf q) ≤ V := by
    have hqv (z : ℝ) : q y - (V - (p x - p z)) ≤ iInf q := by
      apply le_ciInf
      intro w
      linarith only [hd x y z w]
    have hpv : p x - (V - (q y - iInf q)) ≤ iInf p := by
      apply le_ciInf
      intro z
      linarith only [hqv z]
    linarith only [hpv]
  let M := ⨆ x, p x - iInf p
  have hub : BddAbove (range fun x ↦ p x - iInf p) := by
    refine ⟨V, ?_⟩
    rintro _ ⟨x, rfl⟩
    linarith only [hsum x 0, ciInf_le hqb 0]
  refine ⟨fun x ↦ p x - iInf p, fun x ↦ q x - iInf q, iInf p - iInf q, M,
    fun _ _ h ↦ sub_le_sub_right (hp h) _, fun _ _ h ↦ sub_le_sub_right (hq h) _,
    fun x ↦ ⟨sub_nonneg.mpr (ciInf_le hpb x), le_ciSup hub x⟩, ?_, ?_⟩
  · intro y
    have hM : M ≤ V - (q y - iInf q) := ciSup_le fun x ↦
      le_sub_iff_add_le.mpr (hsum x y)
    exact ⟨sub_nonneg.mpr (ciInf_le hqb y), by linarith only [hM]⟩
  · intro x
    rw [he, Pi.sub_apply]
    ring

/-- A pointwise Kolmogorov bound suffices for bounded variation, even at
discontinuities of the test function. -/
theorem integral_sub_le_of_eVariationOn {μ η : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure η] {D : ℝ} (h : ∀ t, |μ.real (Iic t) - η.real (Iic t)| ≤ D)
    {f : ℝ → ℝ} {V : ℝ} (hV : 0 ≤ V) (hf : eVariationOn f univ ≤ ENNReal.ofReal V) (t : ℝ) :
    |(∫ x, f (t - x) ∂μ) - ∫ x, f (t - x) ∂η| ≤ V * D := by
  obtain ⟨p, q, C, M, hp, hq, hpb, hqb, he⟩ := bounded_jordan hV hf
  let P := fun x ↦ p (t - x)
  let Q := fun x ↦ q (t - x)
  have hP : Antitone P := fun _ _ h ↦ hp (sub_le_sub_left h _)
  have hQ : Antitone Q := fun _ _ h ↦ hq (sub_le_sub_left h _)
  have hPb (x) : P x ∈ Icc 0 M := hpb _
  have hQb (x) : Q x ∈ Icc 0 (V - M) := hqb _
  have hInt (ρ : Measure ℝ) [IsProbabilityMeasure ρ] :
      ∫ x, f (t - x) ∂ρ = (∫ x, P x ∂ρ) - (∫ x, Q x ∂ρ) + C := by
    have iP := anti_integrable ρ hP hPb
    have iQ := anti_integrable ρ hQ hQb
    simp_rw [he]
    have iPQ : Integrable (fun x => P x - Q x) ρ := iP.sub iQ
    change ∫ x, P x - Q x + C ∂ρ = _
    rw [integral_add iPQ (integrable_const C), integral_sub iP iQ, integral_const,
      probReal_univ, one_smul]
  rw [hInt, hInt, add_sub_add_right_eq_sub, sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (anti_integral_sub_le h hP hPb)
    (anti_integral_sub_le h hQ hQb)).trans_eq ?_)
  ring

end
end Erdos490

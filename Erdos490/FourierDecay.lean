module

public import Mathlib

/-!
# Suppression of large angular frequencies

The trigonometric polynomial `(1 + cos x)² / 4` majorizes the positive
part of `cos x`. Its average over large numbers of periods is 3/8. This
gives a fixed amount of decay per occupied dyadic interval.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Erdos490

private lemma integral_cos_upper {r w : ℝ} (hr : 0 < r) (hw : 64 / r ≤ |w|) :
    ∫ u in Ioc r (2 * r), cos (w * u) ≤ r / 32 := by
  have hw' : 0 < |w| := lt_of_lt_of_le (by positivity) hw
  rw [← intervalIntegral.integral_of_le (show r ≤ 2 * r by linarith),
    intervalIntegral.integral_comp_mul_left cos (abs_pos.mp hw'), integral_cos,
    smul_eq_mul]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ hw']
  have h₁ := abs_sub (sin (w * (2 * r))) (sin (w * r))
  have h₂ := abs_sin_le_one (w * (2 * r))
  have h₃ := abs_sin_le_one (w * r)
  linarith [(div_le_iff₀ hr).mp hw]

private def majorant (w u : ℝ) := (3/8 : ℝ) + 1/2 * cos (w*u) + 1/8 * cos (2*w*u)

private lemma majorant_le {r w : ℝ} (hr : 0 < r) (hw : 64 / r ≤ |w|) :
    ∫ u in Ioc r (2 * r), majorant w u ≤ 7 * r / 16 := by
  have hc (v : ℝ) : Integrable (fun u ↦ cos (v*u)) (volume.restrict (Ioc r (2*r))) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hz : Integrable (fun _ ↦ (3/8 : ℝ)) (volume.restrict (Ioc r (2*r))) :=
    Continuous.integrableOn_Ioc (by fun_prop)
  have hw₂ : 64 / r ≤ |2*w| := by
    rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg w]
  unfold majorant
  have hsum : Integrable (fun u ↦ 3/8 + 1/2 * cos (w*u)) (volume.restrict (Ioc r (2*r))) :=
    hz.add ((hc w).const_mul (1/2))
  rw [integral_add hsum ((hc (2*w)).const_mul _),
    integral_add hz ((hc w).const_mul _), setIntegral_const, smul_eq_mul,
    Real.volume_real_Ioc, max_eq_left (by linarith), integral_const_mul, integral_const_mul]
  linarith [integral_cos_upper hr hw, integral_cos_upper hr hw₂]

private lemma majorant_pointwise {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) (w u : ℝ) :
    b - majorant w u ≤ b * (1 - cos (w*u)) := by
  unfold majorant
  rw [mul_assoc 2, cos_two_mul]
  rcases le_total (cos (w*u)) 0 with h | h
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos hb h, sq_nonneg (1 + cos (w*u))]
  · nlinarith [mul_le_of_le_one_left h hb', sq_nonneg (1 - cos (w*u))]

/-- Each occupied interval gives a fixed loss in the logarithm of the
modulus of the characteristic function of the small jumps. -/
theorem decay_interval {b : ℝ → ℝ} {r w : ℝ} (hr : 0 < r) (hw : 64 / r ≤ |w|)
    (hb : ∀ u, b u ∈ Icc (0:ℝ) 1) (hbi : Integrable b)
    (hocc : r / 2 ≤ ∫ u in Ioc r (2*r), b u)
    (hi : IntegrableOn (fun u ↦ b u * (1 - cos (w*u)) / u) (Ioc r (2*r))) :
    1 / 32 ≤ ∫ u in Ioc r (2*r), b u * (1 - cos (w*u)) / u := by
  have hm : IntegrableOn (majorant w) (Ioc r (2*r)) :=
    Continuous.integrableOn_Ioc (by unfold majorant; fun_prop)
  have h₂ : Integrable (fun u ↦ b u * (1 - cos (w*u)) / u)
      (volume.restrict (Ioc r (2*r))) := hi
  have h := setIntegral_mono_on ((hbi.integrableOn (s := Ioc r (2*r))).sub hm)
    (h₂.const_mul (2*r)) measurableSet_Ioc (by
      intro u hu
      have hu₀ := hr.trans hu.1
      have hu₁ := hu.2
      refine (majorant_pointwise (hb u).1 (hb u).2 w u).trans ?_
      have h₀ := (hb u).1
      have h₁ : 0 ≤ 1 - cos (w*u) := sub_nonneg.mpr (cos_le_one _)
      rw [← mul_div_assoc, le_div_iff₀ hu₀, mul_comm (2*r)]
      exact mul_le_mul_of_nonneg_left hu₁ (mul_nonneg h₀ h₁))
  simp only [Pi.sub_apply] at h
  rw [integral_const_mul, integral_sub hbi.integrableOn hm] at h
  apply le_of_mul_le_mul_left _ hr
  linarith [majorant_le hr hw]

/-- Width and left endpoint of the `k`th dyadic interval below 1. -/
def radius (k : ℕ) : ℝ := (1/2 : ℝ)^(k+1)

theorem radius_pos (k : ℕ) : 0 < radius k := by
  unfold radius
  positivity

private theorem double_radius (k : ℕ) : 2 * radius k = (1/2 : ℝ)^k := by
  unfold radius
  rw [pow_succ]
  ring

private def band (k : ℕ) : Set ℝ := Ioc (radius k) (2 * radius k)

private theorem bands_disjoint {i j : ℕ} (h : i < j) : Disjoint (band i) (band j) := by
  apply Disjoint.symm
  apply Ioc_disjoint_Ioc_of_le
  rw [double_radius]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) h

private theorem total_contribution {s : Finset ℕ} {a d c : ℝ} {F : ℝ → ℝ}
    (hi : IntegrableOn F (Ioc a d)) (hp : ∀ u ∈ Ioc a d, 0 ≤ F u)
    (hs : ∀ k ∈ s, band k ⊆ Ioc a d)
    (h : ∀ k ∈ s, c ≤ ∫ u in band k, F u) :
    s.card * c ≤ ∫ u in Ioc a d, F u := by
  have hpw : (s : Set ℕ).PairwiseDisjoint band := by
    intro i _ j _ hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact bands_disjoint hij
    · exact (bands_disjoint hij).symm
  have hs' : (⋃ k ∈ s, band k) ⊆ Ioc a d := iUnion₂_subset hs
  have hmono := setIntegral_mono_set hi (ae_restrict_of_forall_mem measurableSet_Ioc hp)
    (Eventually.of_forall hs')
  rw [integral_biUnion_finset s (s := band) (fun _ _ ↦ measurableSet_Ioc) hpw
    (fun k hk ↦ hi.mono_set (hs k hk))] at hmono
  simpa using (Finset.sum_le_sum h).trans hmono

/-- The only hypothesis on the varying color used for the translation estimate. -/
def occupied (b : ℕ → ℝ → ℝ) : Set ℕ :=
  {k | ∀ᶠ j in atTop, radius k / 2 ≤ ∫ u in Ioc (radius k) (2 * radius k), b j u}

private lemma pick_below {b : ℕ → ℝ → ℝ} (hd : (occupied b).Infinite)
    {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    ∃ s : Finset ℕ, s.card = m ∧ ∀ k ∈ s, k ∈ occupied b ∧ band k ⊆ Ioc 0 σ := by
  obtain ⟨n, hn⟩ := eventually_atTop.1
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ))
      (by norm_num)).eventually (gt_mem_nhds hσ))
  obtain ⟨s, hs, hs'⟩ := (hd.sdiff (finite_Iio n)).exists_subset_card_eq m
  refine ⟨s, hs', fun k hk ↦ ⟨(hs hk).1, Ioc_subset_Ioc (radius_pos _).le ?_⟩⟩
  rw [double_radius]
  exact (hn k (le_of_not_gt (hs hk).2)).le

/-- Exponential decay from `m` fixed disjoint intervals below `σ`,
uniform beyond a single frequency threshold. -/
theorem dyadic_decay {b : ℕ → ℝ → ℝ} (hd : (occupied b).Infinite)
    (hb : ∀ j u, b j u ∈ Icc (0:ℝ) 1) (hbi : ∀ j, Integrable (b j))
    {σ : ℝ} (hσ : 0 < σ) (m : ℕ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ j in atTop, ∀ w : ℝ, T ≤ |w| →
      IntegrableOn (fun u ↦ b j u * (1 - cos (w*u)) / u) (Ioc 0 σ) →
      (m : ℝ) / 32 ≤ ∫ u in Ioc 0 σ, b j u * (1 - cos (w*u)) / u := by
  obtain ⟨s, hs, hs'⟩ := pick_below hd hσ m
  have hpos : ∀ k ∈ s, 0 ≤ 64 / radius k :=
    fun k _ ↦ div_nonneg (by norm_num) (radius_pos k).le
  refine ⟨∑ k ∈ s, 64 / radius k, Finset.sum_nonneg hpos, ?_⟩
  have hev : ∀ᶠ j in atTop, ∀ k ∈ s, radius k / 2 ≤ ∫ u in band k, b j u :=
    (eventually_all_finset s).mpr (fun k hk ↦ (hs' k hk).1)
  filter_upwards [hev] with j hj
  intro w hw hi
  rw [← hs, div_eq_mul_one_div]
  apply total_contribution hi _ (fun k hk ↦ (hs' k hk).2)
  · intro k hk
    exact decay_interval (radius_pos _) ((Finset.single_le_sum hpos hk).trans hw) (hb j)
      (hbi j) (hj k hk) (hi.mono_set (hs' k hk).2)
  · intro u hu
    exact div_nonneg (mul_nonneg (hb j u).1 (sub_nonneg.mpr (cos_le_one _))) hu.1.le

/-- A fixed collection of occupied intervals above the cutoff makes the
probability of no large jump small. -/
theorem dyadic_mass {b : ℕ → ℝ → ℝ} (hd : (occupied b).Infinite)
    (hb : ∀ j u, b j u ∈ Icc (0:ℝ) 1) (hbi : ∀ j, Integrable (b j))
    (m : ℕ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ᶠ j in atTop,
      (m : ℝ) / 4 ≤ ∫ u in Ioc σ 1, b j u / u := by
  obtain ⟨s, hs, hs'⟩ := hd.exists_subset_card_eq m
  obtain ⟨n, hn⟩ := s.finite_toSet.bddAbove
  have hσ := radius_pos n
  refine ⟨radius n, hσ, pow_le_one₀ (by norm_num) (by norm_num), ?_⟩
  have hsub : ∀ k ∈ s, band k ⊆ Ioc (radius n) 1 := by
    intro k hk
    apply Ioc_subset_Ioc
    · exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_succ (hn hk))
    · rw [double_radius]
      exact pow_le_one₀ (by norm_num) (by norm_num)
  have hev : ∀ᶠ j in atTop, ∀ k ∈ s, radius k / 2 ≤ ∫ u in band k, b j u :=
    (eventually_all_finset s).mpr (fun _ hk ↦ hs hk)
  filter_upwards [hev] with j hj
  have hi : IntegrableOn (fun u ↦ b j u / u) (Ioc (radius n) 1) := by
    simp only [div_eq_inv_mul]
    refine (hbi j).integrableOn.bdd_mul (c := (radius n)⁻¹)
      (Measurable.aestronglyMeasurable (by fun_prop))
      (ae_restrict_of_forall_mem measurableSet_Ioc ?_)
    intro u hu
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hσ.trans hu.1))]
    simpa only [one_div] using one_div_le_one_div_of_le hσ hu.1.le
  rw [← hs', div_eq_mul_one_div]
  apply total_contribution hi _ hsub
  · intro k hk
    have hr := radius_pos k
    have hi' : Integrable (fun u ↦ b j u / u) (volume.restrict (band k)) :=
      hi.mono_set (hsub k hk)
    have h := setIntegral_mono_on (hbi j).integrableOn (hi'.const_mul (2 * radius k))
      (show MeasurableSet (band k) from measurableSet_Ioc) (by
        intro u hu
        rw [← mul_div_assoc, le_div_iff₀ (hr.trans hu.1), mul_comm (2 * radius k)]
        exact mul_le_mul_of_nonneg_left hu.2 (hb j u).1)
    rw [integral_const_mul] at h
    apply le_of_mul_le_mul_left _ hr
    linarith [hj k hk]
  · intro u hu
    exact div_nonneg (hb j u).1 (hσ.trans hu.1).le

private lemma enough_intervals {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, exp (-((m : ℝ) / 32)) ≤ ε := by
  obtain ⟨x, hx⟩ := eventually_atTop.mp
    (tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hε))
  obtain ⟨m, hm⟩ := exists_nat_gt (32 * x)
  exact ⟨m, (hx _ (show x ≤ (m : ℝ) / 32 by linarith)).le⟩

/-- A uniform exponential tail bound, with the frequency threshold fixed
before passing to large `j`. -/
theorem fourier_tail {b : ℕ → ℝ → ℝ} (hd : (occupied b).Infinite)
    (hb : ∀ j u, b j u ∈ Icc (0:ℝ) 1) (hbi : ∀ j, Integrable (b j))
    {σ δ : ℝ} (hσ : 0 < σ) (hδ : 0 < δ) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ j in atTop, ∀ w : ℝ, T ≤ |w| →
      IntegrableOn (fun u ↦ b j u * (1 - cos (w*u)) / u) (Ioc 0 σ) →
      exp (-(∫ u in Ioc 0 σ, b j u * (1 - cos (w*u)) / u)) ≤ δ := by
  obtain ⟨m, hm⟩ := enough_intervals hδ
  obtain ⟨T, hT, h⟩ := dyadic_decay hd hb hbi hσ m
  refine ⟨T, hT, ?_⟩
  filter_upwards [h] with j hj
  intro w hw hi
  exact (exp_le_exp.mpr (neg_le_neg (hj w hw hi))).trans hm

theorem cutoff_mass {b : ℕ → ℝ → ℝ} (hd : (occupied b).Infinite)
    (hb : ∀ j u, b j u ∈ Icc (0:ℝ) 1) (hbi : ∀ j, Integrable (b j))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ ∀ᶠ j in atTop,
      exp (-(∫ u in Ioc σ 1, b j u / u)) ≤ ε := by
  obtain ⟨m, hm⟩ := enough_intervals hε
  obtain ⟨σ, hσ, hσ', h⟩ := dyadic_mass hd hb hbi m
  refine ⟨σ, hσ, hσ', ?_⟩
  filter_upwards [h] with j hj
  exact (exp_le_exp.mpr (neg_le_neg (le_trans
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : (m : ℝ) / 32 ≤ m / 4) hj))).trans hm

end Erdos490

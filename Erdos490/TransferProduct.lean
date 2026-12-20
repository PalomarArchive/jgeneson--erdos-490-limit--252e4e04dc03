module

public import Erdos490.Comparison

/-!
# From the two densities to the product

Only the old densities need an upper bound. The new ones may be replaced
by their minima with the old values when estimating the loss.
-/

@[expose] public section
noncomputable section

open Filter Real Set Topology

namespace Erdos490

private lemma density_nonneg (K : ℕ) {N : ℕ} (h : 1 < N)
    (P : ℕ → Bool) (R : ℚ → Bool) (i : Bool) : 0 ≤ colorDensity K N P R i 1 :=
  mixedDensity_nonneg K R i (fun _ hp => (mem_colorPrimes.mp hp).2.1)
    (log_pos (by exact_mod_cast h)) _

private lemma smooth_bounds (K : ℕ) (R : ℚ → Bool) :
    fiberMass K R true * fiberMass K R false / mertens K ∈ Icc (0:ℝ) (mertens K) := by
  have h := mertens_pos K
  have h₁ := fiberMass_pos K R true
  have h₂ := fiberMass_pos K R false
  refine ⟨by positivity, (div_le_iff₀ h).mpr ?_⟩
  exact mul_le_mul (fiberMass_le K R true) (fiberMass_le K R false) h₂.le h.le

private lemma density_loss {x y u v η : ℝ} (hη : 0 < η)
    (hx : x ∈ Icc (0:ℝ) 2) (hy : y ∈ Icc (0:ℝ) 2)
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (h₁ : x ≤ u + 4*η) (h₂ : y ≤ v + 4*η) :
    x*y ≤ u*v + 16*η := by
  have h₃ : x ≤ min u x + 4*η := by
    rcases le_total u x with h|h
    · rwa [min_eq_left h]
    · rw [min_eq_right h]; linarith
  have h₄ : 0 ≤ min u x := le_min hu hx.1
  have h₅ : min u x ≤ 2 := (min_le_right _ _).trans hx.2
  linarith only [mul_le_mul_of_nonneg_right h₃ hy.1, mul_le_mul_of_nonneg_left h₂ h₄,
    mul_le_mul_of_nonneg_right (min_le_left u x) hv,
    mul_le_mul_of_nonneg_left hy.2 hη.le, mul_le_mul_of_nonneg_left h₅ hη.le]

private lemma product_loss {x y m n H D L η : ℝ}
    (hη : 0 < η) (hx : x ∈ Icc (0:ℝ) 4) (hn : 0 ≤ n) (hL : 0 ≤ L)
    (hH : H ∈ Icc (0:ℝ) D) (hmn : m ≤ n + 2*η) (hnL : n ≤ L)
    (hxy : x ≤ y + 16*η) :
    m*H*x ≤ n*H*y + η*((8+16*L)*D) := by
  have h : m*x ≤ n*y + η*(8+16*L) := by
    linarith only [mul_le_mul_of_nonneg_right hmn hx.1,
      mul_le_mul_of_nonneg_left hx.2 hη.le, mul_le_mul_of_nonneg_left hxy hn,
      mul_le_mul_of_nonneg_left hnL hη.le]
  linarith only [mul_le_mul_of_nonneg_right h hH.1,
    mul_le_mul_of_nonneg_left hH.2 (by positivity : 0 ≤ η*(8+16*L))]

/-- At fixed cutoff a fixed small error in each density suffices. -/
theorem density_tolerance (K : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hM : ∃ L : ℝ, Tendsto (fun N : ℕ => mertens N / Real.log N) atTop (𝓝 L)) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ᶠ N : ℕ in atTop, ∀ᶠ X : ℕ in atTop,
      ∀ (P Q : ℕ → Bool) (R : ℚ → Bool),
      (∀ i, colorDensity K N P R i 1 ≤ 2) →
      (∀ i, colorDensity K N P R i 1 ≤ colorDensity K X Q R i 1 + 4*η) →
      densityProduct K N P R ≤ densityProduct K X Q R + ε := by
  obtain ⟨L,hL⟩ := hM
  let T := |L|+1
  have hT : 0 < T := by unfold T; positivity
  have hK := mertens_pos K
  let η := min 1 (ε / ((8+16*T)*mertens K))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1 := min_le_left _ _
  have hηε : η * ((8+16*T)*mertens K) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have he := Metric.tendsto_nhds.mp hL η hη
  refine ⟨η,hη,hη',?_⟩
  filter_upwards [he, eventually_gt_atTop 1] with N hN hN'
  filter_upwards [he, eventually_gt_atTop 1] with X hX hX'
  rw [Real.dist_eq, abs_lt] at hN hX
  intro P Q R hb hd
  have h₁ (i : Bool) : colorDensity K N P R i 1 ∈ Icc (0:ℝ) 2 :=
    ⟨density_nonneg K hN' P R i, hb i⟩
  have h₂ := density_nonneg K hX' Q R
  have hprod := density_loss hη (h₁ true) (h₁ false) (h₂ true) (h₂ false) (hd true) (hd false)
  have hx : colorDensity K N P R true 1 * colorDensity K N P R false 1 ∈ Icc (0:ℝ) 4 := by
    refine ⟨mul_nonneg (h₁ true).1 (h₁ false).1, ?_⟩
    exact (mul_le_mul (hb _) (hb _) (h₁ false).1 (by norm_num)).trans (by norm_num)
  have hn : 0 ≤ mertens X / log X :=
    div_nonneg (mertens_pos X).le (log_natCast_nonneg X)
  have hm : mertens N / log N ≤ mertens X / log X + 2*η := by linarith [hN.2,hX.1]
  have ht : mertens X / log X ≤ T := by unfold T; linarith [hX.2, le_abs_self L]
  have h := product_loss hη hx hn hT.le (smooth_bounds K R) hm ht hprod
  unfold densityProduct
  linarith only [h, hηε]

end Erdos490

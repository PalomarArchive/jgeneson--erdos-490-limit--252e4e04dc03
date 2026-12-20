module

public import Erdos490.CDF
public import Erdos490.CDFTail
public import Erdos490.FibersUniform
public import Erdos490.TransferWindow

/-!
# Targets from an approximation of the prime tails

The cutoff a may tend to zero arbitrarily slowly. The cost of replacing the
large primes is at most the Poisson error plus 2 B a. The remaining density
has a uniformly small tail on each interval bounded away from zero.
-/

@[expose] public section

namespace Erdos490
open Real MeasureTheory Filter Set Topology
noncomputable section

variable (K : ℕ) (R : ℚ → Bool) (i : Bool) {S : Finset ℕ} {r L t : ℝ}

/-- An explicit sufficient condition for the pointwise tail required for
completion in a window of width δ. -/
theorem mixedDensity_tail_window {δ : ℝ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hbig : ∀ p ∈ S, K < p) (hr : 4 ≤ r) (hb : ∀ p ∈ S, log p ≤ r)
    (hK : log K ≤ r) (hL : 0 < L) (hδ : 0 < δ) (ha : r / L ≤ 1 / 2)
    (ha' : r / L ≤ δ ^ 3 / (2 * tailConstant K)) (ht : δ ≤ t) :
    mixedDensity S K R i L t ≤ δ * exp (-t) := by
  have hc := tailConstant_pos K
  have hr' : 0 < r := by linarith
  have ht' : 0 < t := hδ.trans_le ht
  have hl : 2 * r ≤ L := by
    linarith [(div_le_iff₀ hL).mp ha]
  have hu : 2 * r * tailConstant K ≤ δ ^ 3 * L := by
    linarith only [(div_le_div_iff₀ hL (by positivity)).mp ha']
  have h1 : L * δ / (2 * r) ≤ L * t / r - t := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left ht hL.le, mul_le_mul_of_nonneg_right hl ht'.le]
  have h2 : L * δ / (2 * r) ≤ exp (L * t / r - t) :=
    h1.trans (by linarith [add_one_le_exp (L * t / r - t)])
  refine (mixedDensity_tail_strong K R i hS hbig hr hb hK hL ht').trans ?_
  rw [neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_assoc,
    ← exp_add, neg_add_eq_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 hδ.le)
  refine (div_le_div_of_nonneg_left hc.le hδ ht).trans ?_
  field_simp
  linarith only [hu]

private lemma primeIntensity_nonneg (hS : ∀ p ∈ S, Nat.Prime p) (hL : 0 < L) :
    ∀ᵐ x ∂primeIntensity S L, 0 ≤ x := by
  have hz : primeIntensity S L (Iio 0) = 0 := by
    rw [primeIntensity, Measure.finsetSum_apply]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have h : log p / L ∉ Iio 0 := not_lt.mpr (div_nonneg
      (log_nonneg (Nat.one_le_cast.mpr (hS p hp).one_le)) hL.le)
    simp [primeAtom, Measure.smul_apply, h]
  simpa only [mem_Iio, not_lt] using measure_eq_zero_iff_ae_notMem.mp hz

private lemma mixed_targets_at_cutoff {a δ η B : ℝ} (hS : ∀ p ∈ S, Nat.Prime p)
    (hbig : ∀ p ∈ S, K < p) (hL : 0 < L) (hr : 4 ≤ a * L) (hK : log K ≤ a * L)
    (hδ : 0 < δ) (hd : δ ≤ 1/4) (he : 6*δ ≤ η) (ha : a ≤ 1/2)
    (ha' : a ≤ δ ^ 3 / (2 * tailConstant K))
    (hp : 2 * exp (-(a*L)) * L ≤ δ / 2) (haB : 2 * B * a ≤ δ / 2)
    (c : Color) (hdiff : ∀ v : ℝ, 0 ≤ v →
      |(primeIntensity (S.filter fun p : ℕ ↦ a * L < log p) L).real (Ioi v) -
        (c.intensity 0 1).real (Ioi v)| ≤ B * (a / L)) :
    (∃ t ∈ Icc (1-η) (1:ℝ), mixedDensity S K R i L 1 ≤ c.q t + η) ∧
      ∃ t ∈ Icc (1-η) (1:ℝ), c.q t ≤ mixedDensity S K R i L 1 + η := by
  let U := S.filter fun p : ℕ ↦ log p ≤ a * L
  let V := S.filter fun p : ℕ ↦ a * L < log p
  have hu : ∀ p ∈ U, Nat.Prime p := fun p h ↦ hS p (Finset.mem_filter.mp h).1
  have hv : ∀ p ∈ V, Nat.Prime p := fun p h ↦ hS p (Finset.mem_filter.mp h).1
  refine c.mixed_targets K R i hu hL hδ hd he ?_ ?_
  · intro t ht
    refine mixedDensity_tail_window K R i hu (fun p h ↦ hbig p (Finset.mem_filter.mp h).1)
      hr (fun _ h ↦ (Finset.mem_filter.mp h).2) hK hL hδ ?_ ?_ ht
    · rwa [mul_div_cancel_right₀ _ hL.ne']
    · rwa [mul_div_cancel_right₀ _ hL.ne']
  · have hc := mixedDensity_jumpLaw_sub_le K R i hu hL (primeIntensity_nonneg hv hL)
      ((c.intensity_support 0 1).mono fun _ h ↦ h.le) hdiff 1
    have hB : 2 * L * (B * (a / L)) = 2 * B * a := by field_simp
    rw [hB] at hc
    unfold Color.law
    refine (abs_sub_le _ _ _).trans ((add_le_add (poisson_at_cutoff K R i hS hL (a * L) 1)
      hc).trans ?_)
    linarith only [haB,hp]

/-- A tail discrepancy at most B a / log N gives both comparison targets.
The threshold is independent of both colorings and of the approximating color. -/
theorem mixed_targets_eventually {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (hr : ∀ᶠ N : ℕ in atTop, √(log N) ≤ a N * log N)
    {K : ℕ} (hK : 2 ≤ K) {B : ℝ} (hB : 1 ≤ B) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ (P : ℕ → Bool) (R : ℚ → Bool) (i : Bool) (c : Color),
      (∀ v : ℝ, 0 ≤ v →
        |(primeIntensity ((colorPrimes K N P i).filter fun p : ℕ ↦ a N * log N < log p)
          (log N)).real (Ioi v) - (c.intensity 0 1).real (Ioi v)| ≤ B * (a N / log N)) →
      (∃ t ∈ Icc (1-η) (1:ℝ), colorDensity K N P R i 1 ≤ c.q t + η) ∧
        ∃ t ∈ Icc (1-η) (1:ℝ), c.q t ≤ colorDensity K N P R i 1 + η := by
  let δ := min (1/4) (η/6)
  have hδ : 0 < δ := by unfold δ; positivity
  have hd : δ ≤ 1/4 := min_le_left _ _
  have he : 6*δ ≤ η := by linarith [show δ ≤ η/6 from min_le_right _ _]
  have hL : Tendsto (fun N : ℕ ↦ log N) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hK' : 0 ≤ log K := log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hc := tailConstant_pos K
  have hB' : 0 < B := by linarith
  filter_upwards [hr, hL.eventually (eventually_gt_atTop 0),
    (tendsto_sqrt_atTop.comp hL).eventually (eventually_ge_atTop (log K + 4)),
    (poisson_error_tendsto.comp hL).eventually (ge_mem_nhds (half_pos hδ)),
    ha.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    ha.eventually (ge_mem_nhds (by positivity : 0 < δ ^ 3 / (2 * tailConstant K))),
    ha.eventually (ge_mem_nhds (by positivity : 0 < δ / (4 * B)))]
    with N hcut hpos hs hp ha1 ha2 ha3
  change log K + 4 ≤ √(log N) at hs
  change 2 * exp (-√(log N)) * log N ≤ δ / 2 at hp
  intro P R i c hdiff
  refine mixed_targets_at_cutoff K R i (S := colorPrimes K N P i) (a := a N)
    (fun _ h ↦ (mem_colorPrimes.mp h).2.1) (fun _ h ↦ (mem_colorPrimes.mp h).2.2.1)
    hpos (by linarith) (by linarith) hδ hd he ha1 ha2 ?_ ?_ c hdiff
  · exact le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg hcut)) (by norm_num)) hpos.le) hp
  · linarith only [(le_div_iff₀ (by positivity : 0 < 4 * B)).mp ha3]

end
end Erdos490

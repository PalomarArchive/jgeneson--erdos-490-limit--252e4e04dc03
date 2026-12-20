module

public import Erdos490.FibersWeights

/-!
# The smooth profile

We compute its integral by summing the jumps of the optimal fiber size. The
jump at each positive integer is zero or one, and a nonzero jump can occur only
at a smooth integer. This also controls the total variation of the profile.
-/

@[expose] public section

namespace Erdos490
open Real Finset MeasureTheory
noncomputable section

/-- Increase in the maximum when the cutoff first includes `n`. -/
def fiberJump (K : ℕ) (R : ℚ → Bool) (i : Bool) (n : ℕ) : ℝ :=
  (fiberSize K R i n : ℝ) - fiberSize K R i (n-1)

/-- The smooth profile `F_i` on the logarithmic scale. -/
def fiberProfile (K : ℕ) (R : ℚ → Bool) (i : Bool) (t : ℝ) : ℝ :=
  exp (-t) * fiberSize K R i ⌊exp t⌋₊

/-- Integral `H_i` of the smooth profile. -/
def fiberMass (K : ℕ) (R : ℚ → Bool) (i : Bool) : ℝ :=
  ∫ t : ℝ, fiberProfile K R i t

variable (K : ℕ) (R : ℚ → Bool) (i : Bool)

theorem fiberJump_nonneg (n : ℕ) : 0 ≤ fiberJump K R i n :=
  sub_nonneg.mpr (Nat.cast_le.mpr (fiberSize_mono K R i (Nat.sub_le ..)))

@[simp] theorem fiberJump_zero : fiberJump K R i 0 = 0 := by simp [fiberJump]

private theorem erase_last {s : Finset ℕ} {n : ℕ} (h : GoodFiber K R i n s) :
    GoodFiber K R i (n-1) (s.erase n) := by
  refine ⟨fun m hm => ?_, ?_⟩
  · obtain ⟨hne, hm⟩ := mem_erase.mp hm
    obtain ⟨hle, hs⟩ := Nat.mem_smoothNumbersUpTo.mp (h.1 hm)
    exact Nat.mem_smoothNumbersUpTo.mpr ⟨by omega, hs⟩
  · exact fun x hx y hy => h.2 x (mem_of_mem_erase hx) y (mem_of_mem_erase hy)

theorem fiberJump_le_one (n : ℕ) : fiberJump K R i n ≤ 1 := by
  obtain ⟨s, hs, he⟩ := fiberSize_attained K R i n
  have hj : fiberSize K R i n ≤ fiberSize K R i (n-1) + 1 := by
    have hm := (erase_last K R i hs).card_le
    by_cases hn : n ∈ s
    · rw [card_erase_of_mem hn] at hm
      omega
    · rw [erase_eq_of_notMem hn] at hm
      omega
  unfold fiberJump
  rw [sub_le_iff_le_add', ← Nat.cast_one (R := ℝ), ← Nat.cast_add]
  exact Nat.cast_le.mpr hj

theorem fiberJump_eq_zero {n : ℕ} (hn : n ∉ Nat.smoothNumbers (K+1)) :
    fiberJump K R i n = 0 := by
  obtain ⟨s, hs, he⟩ := fiberSize_attained K R i n
  have hm := (erase_last K R i hs).card_le
  have hns : n ∉ s := fun h => hn (Nat.mem_smoothNumbersUpTo.mp (hs.1 h)).2
  rw [erase_eq_of_notMem hns, he] at hm
  exact le_antisymm (sub_nonpos.mpr (Nat.cast_le.mpr hm)) (fiberJump_nonneg K R i n)

@[simp] theorem fiberJump_one : fiberJump K R i 1 = 1 := by
  have h : 1 ≤ fiberSize K R i 1 := fiberSize_pos K R i (by decide)
  refine le_antisymm (fiberJump_le_one K R i 1) ?_
  simp only [fiberJump, tsub_self, fiberSize_zero, Nat.cast_zero, sub_zero]
  exact_mod_cast h

theorem sum_fiberJump (n : ℕ) :
    ∑ m ∈ range (n+1), fiberJump K R i m = (fiberSize K R i n : ℝ) := by
  induction n with
  | zero => simp [fiberSize_zero]
  | succ n ih =>
    rw [sum_range_succ, ih]
    simp [fiberJump]

theorem fiberProfile_nonneg (t : ℝ) : 0 ≤ fiberProfile K R i t := by
  unfold fiberProfile
  positivity

theorem fiberProfile_zero_of_neg {t : ℝ} (ht : t < 0) : fiberProfile K R i t = 0 := by
  have h : ⌊exp t⌋₊ < 1 := (Nat.floor_lt (exp_pos t).le).mpr (by simpa using exp_lt_one_iff.mpr ht)
  simp [fiberProfile, show ⌊exp t⌋₊ = 0 by omega, fiberSize_zero]

theorem fiberProfile_le_one (t : ℝ) : fiberProfile K R i t ≤ 1 := by
  have h := fiberSize_le K R i ⌊exp t⌋₊
  have hm := Nat.smoothNumbersUpTo_card_add_roughNumbersUpTo_card ⌊exp t⌋₊ (K+1)
  have hc : fiberSize K R i ⌊exp t⌋₊ ≤ ⌊exp t⌋₊ := by omega
  rw [fiberProfile, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le (exp_pos t).le)

/-- A bound uniform in the ratio coloring. -/
theorem fiberProfile_le_exp (t : ℝ) :
    fiberProfile K R i t ≤ 2 ^ (K+1).primesBelow.card * exp (-t / 2) := by
  have hc := (fiberSize_le K R i ⌊exp t⌋₊).trans
    (Nat.smoothNumbersUpTo_card_le ⌊exp t⌋₊ (K+1))
  have hs : (⌊exp t⌋₊.sqrt : ℝ) ≤ exp (t/2) := by
    apply le_of_sq_le_sq _ (exp_pos _).le
    rw [← exp_nat_mul, show (2 : ℕ) * (t/2 : ℝ) = t by norm_num; ring]
    rw [← Nat.cast_pow]
    exact (Nat.cast_le.mpr (Nat.sqrt_le' _)).trans (Nat.floor_le (exp_pos _).le)
  calc
    _ ≤ exp (-t) * ((2 : ℝ) ^ (K+1).primesBelow.card * (⌊exp t⌋₊.sqrt : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      exact_mod_cast hc
    _ ≤ exp (-t) * ((2 : ℝ) ^ (K+1).primesBelow.card * exp (t / 2)) := by gcongr
    _ = _ := by rw [mul_left_comm, ← exp_add]; congr 2; ring



private theorem jump_upper (n : ℕ) :
    fiberJump K R i n * (n : ℝ)⁻¹ ≤
      (Nat.smoothNumbers (K+1)).indicator (fun m : ℕ => (m : ℝ)⁻¹) n := by
  by_cases h : n ∈ Nat.smoothNumbers (K+1)
  · rw [Set.indicator_of_mem h]
    exact mul_le_of_le_one_left (by positivity) (fiberJump_le_one K R i n)
  · rw [Set.indicator_of_notMem h, fiberJump_eq_zero K R i h, zero_mul]

private theorem hasSum_smooth_indicator :
    HasSum ((Nat.smoothNumbers (K+1)).indicator (fun m : ℕ => (m : ℝ)⁻¹)) (mertens K) :=
  hasSum_subtype_iff_indicator.mp (hasSum_smooth K)

theorem fiberJump_summable :
    Summable (fun n : ℕ => fiberJump K R i n * (n : ℝ)⁻¹) :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (fiberJump_nonneg K R i n) (by positivity))
    (jump_upper K R i) (hasSum_smooth_indicator K).summable

private def jumpTail (n : ℕ) :=
  (Set.Ici (log (n : ℝ))).indicator (fun t : ℝ => exp (-t) * fiberJump K R i n)

private theorem jumpTail_nonneg (n : ℕ) (t : ℝ) : 0 ≤ jumpTail K R i n t := by
  apply Set.indicator_nonneg
  exact fun _ _ => mul_nonneg (exp_pos _).le (fiberJump_nonneg K R i n)

private theorem jumpTail_int (n : ℕ) : Integrable (jumpTail K R i n) := by
  apply IntegrableOn.integrable_indicator _ measurableSet_Ici
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrableOn_exp_neg_Ioi _).mul_const _

private theorem jumpTail_integral (n : ℕ) :
    ∫ t : ℝ, jumpTail K R i n t = fiberJump K R i n * (n : ℝ)⁻¹ := by
  unfold jumpTail
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi, integral_mul_const,
    integral_exp_neg_Ioi, exp_neg]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [exp_log (by positivity), mul_comm]

private theorem fiberProfile_tsum (t : ℝ) :
    fiberProfile K R i t = ∑' n, jumpTail K R i n t := by
  rw [tsum_eq_sum (s := range (⌊exp t⌋₊ + 1)), fiberProfile, ← sum_fiberJump, mul_sum]
  · refine sum_congr rfl fun n hn => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp [jumpTail, Set.indicator]
    · have h : log (n : ℝ) ≤ t :=
        (log_le_iff_le_exp (by positivity)).mpr
          ((Nat.le_floor_iff (exp_pos t).le).mp (mem_range_succ_iff.mp hn))
      rw [jumpTail, Set.indicator_of_mem (Set.mem_Ici.mpr h)]
  · intro n hn
    have hn' : ⌊exp t⌋₊ < n := lt_of_not_ge (mt mem_range_succ_iff.mpr hn)
    have hn₀ : 0 < n := by omega
    apply Set.indicator_of_notMem
    intro h
    have hle := (log_le_iff_le_exp (show 0 < (n : ℝ) by positivity)).mp h
    exact hn'.not_ge (Nat.le_floor hle)

/-- The jumps have mass `1/n` when the optimal size increases and zero
otherwise. -/
theorem fiberMass_eq : fiberMass K R i = ∑' n : ℕ, fiberJump K R i n * (n : ℝ)⁻¹ := by
  have hs : Summable (fun n => ∫ t : ℝ, ‖jumpTail K R i n t‖) := by
    simp_rw [Real.norm_of_nonneg (jumpTail_nonneg K R i _ _), jumpTail_integral]
    exact fiberJump_summable K R i
  unfold fiberMass
  simp_rw [fiberProfile_tsum]
  rw [← integral_tsum_of_summable_integral_norm (jumpTail_int K R i) hs]
  simp_rw [jumpTail_integral]

theorem one_le_fiberMass : 1 ≤ fiberMass K R i := by
  rw [fiberMass_eq]
  have h := (fiberJump_summable K R i).le_tsum 1 (fun n _ =>
    mul_nonneg (fiberJump_nonneg K R i n) (by positivity))
  simpa using h

theorem fiberMass_pos : 0 < fiberMass K R i :=
  zero_lt_one.trans_le (one_le_fiberMass K R i)

theorem fiberMass_le : fiberMass K R i ≤ mertens K := by
  rw [fiberMass_eq, ← (hasSum_smooth_indicator K).tsum_eq]
  exact (fiberJump_summable K R i).tsum_le_tsum (jump_upper K R i)
    (hasSum_smooth_indicator K).summable

theorem fiberProfile_integrable : Integrable (fiberProfile K R i) := by
  by_contra hn
  exact (fiberMass_pos K R i).ne' (integral_undef hn)

end

end Erdos490

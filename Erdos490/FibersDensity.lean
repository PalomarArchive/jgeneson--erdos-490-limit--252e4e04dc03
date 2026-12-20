module

public import Erdos490.FibersProfile

/-!
# Counting by a harmonic mixture

First work on the unscaled logarithmic axis. The mixture is over all integers
factored over a prescribed finite set of primes, with weights `1/d`. At
`log N`, only `d ≤ N` contribute. Normalizing gives the exact factorization
of the product before taking the Mertens asymptotic.
-/

@[expose] public section

namespace Erdos490
open Finset Real MeasureTheory
noncomputable section

/-- Harmonic sum of the translates of the smooth profile. -/
def mixedProfile (S : Finset ℕ) (K : ℕ) (R : ℚ → Bool) (i : Bool) (t : ℝ) : ℝ :=
  ∑' d : Nat.factoredNumbers S,
    ((d : ℕ) : ℝ)⁻¹ * fiberProfile K R i (t - log (d : ℕ))

/-- Normalized density on the scale `log n / L`. -/
def mixedDensity (S : Finset ℕ) (K : ℕ) (R : ℚ → Bool) (i : Bool) (L t : ℝ) : ℝ :=
  L / (fiberMass K R i * primeProduct S) * mixedProfile S K R i (L*t)

/-- The density for one color at size `N`. -/
def colorDensity (K N : ℕ) (P : ℕ → Bool) (R : ℚ → Bool) (i : Bool) : ℝ → ℝ :=
  mixedDensity (colorPrimes K N P i) K R i (log N)

variable {S : Finset ℕ} (K : ℕ) (R : ℚ → Bool) (i : Bool)

theorem mixedProfile_summable (h : ∀ p ∈ S, Nat.Prime p) (t : ℝ) :
    Summable (fun d : Nat.factoredNumbers S =>
      ((d : ℕ) : ℝ)⁻¹ * fiberProfile K R i (t - log (d : ℕ))) := by
  apply Summable.of_nonneg_of_le _ _ (hasSum_reciprocals h).summable
  · exact fun d => mul_nonneg (by positivity) (fiberProfile_nonneg K R i _)
  · exact fun d => mul_le_of_le_one_right (by positivity) (fiberProfile_le_one K R i _)

theorem mixedProfile_nonneg (S : Finset ℕ) (t : ℝ) : 0 ≤ mixedProfile S K R i t :=
  tsum_nonneg fun _ => mul_nonneg (by positivity) (fiberProfile_nonneg K R i _)

theorem mixedProfile_le (h : ∀ p ∈ S, Nat.Prime p) (t : ℝ) :
    mixedProfile S K R i t ≤ primeProduct S := by
  rw [← (hasSum_reciprocals h).tsum_eq]
  exact (mixedProfile_summable K R i h t).tsum_le_tsum
    (fun d => mul_le_of_le_one_right (by positivity) (fiberProfile_le_one K R i _))
    (hasSum_reciprocals h).summable

theorem mixedProfile_zero_of_neg (S : Finset ℕ) {t : ℝ} (ht : t < 0) :
    mixedProfile S K R i t = 0 := by
  refine Eq.trans (tsum_congr (g := fun _ : Nat.factoredNumbers S => (0 : ℝ)) ?_) tsum_zero
  intro d
  have hd : 1 ≤ (d : ℕ) := Nat.pos_of_ne_zero d.2.1
  have hd' := log_nonneg (show 1 ≤ ((d : ℕ) : ℝ) by exact_mod_cast hd)
  rw [fiberProfile_zero_of_neg K R i (by linarith : t - log (d : ℕ) < 0), mul_zero]

theorem mixedProfile_integral (h : ∀ p ∈ S, Nat.Prime p) :
    ∫ t : ℝ, mixedProfile S K R i t = primeProduct S * fiberMass K R i := by
  let T := fun d : Nat.factoredNumbers S => fun t : ℝ =>
    ((d : ℕ) : ℝ)⁻¹ * fiberProfile K R i (t - log (d : ℕ))
  have hi : ∀ d, Integrable (T d) :=
    fun d => ((fiberProfile_integrable K R i).comp_sub_right _).const_mul _
  have he (d : Nat.factoredNumbers S) :
      ∫ t : ℝ, T d t = ((d : ℕ) : ℝ)⁻¹ * fiberMass K R i := by
    unfold T fiberMass
    rw [integral_const_mul, integral_sub_right_eq_self]
  have hs : Summable (fun d => ∫ t : ℝ, ‖T d t‖) := by
    have hn (d) (t) : 0 ≤ T d t := mul_nonneg (by positivity) (fiberProfile_nonneg K R i _)
    simp_rw [Real.norm_of_nonneg (hn _ _), he]
    exact (hasSum_reciprocals h).summable.mul_right _
  change (∫ t : ℝ, ∑' d, T d t) = _
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [he]
  exact ((hasSum_reciprocals h).mul_right _).tsum_eq

theorem mixedDensity_integral (h : ∀ p ∈ S, Nat.Prime p) {L : ℝ} (hL : 0 < L) :
    ∫ t : ℝ, mixedDensity S K R i L t = 1 := by
  unfold mixedDensity
  rw [integral_const_mul, Measure.integral_comp_mul_left, smul_eq_mul,
    mixedProfile_integral K R i h]
  have hp := primeProduct_pos h
  have hm := fiberMass_pos K R i
  rw [abs_of_pos (inv_pos.mpr hL)]
  field_simp

theorem mixedDensity_nonneg (h : ∀ p ∈ S, Nat.Prime p) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    0 ≤ mixedDensity S K R i L t :=
  mul_nonneg (div_nonneg hL.le (mul_pos (fiberMass_pos K R i) (primeProduct_pos h)).le)
    (mixedProfile_nonneg K R i _ _)

theorem mixedDensity_le (h : ∀ p ∈ S, Nat.Prime p) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    mixedDensity S K R i L t ≤ L := by
  have hp := primeProduct_pos h
  have hm := fiberMass_pos K R i
  calc
    _ ≤ L / (fiberMass K R i * primeProduct S) * primeProduct S := by
      exact mul_le_mul_of_nonneg_left (mixedProfile_le K R i h _) (by positivity)
    _ = L / fiberMass K R i := by field_simp
    _ ≤ L := div_le_self hL.le (one_le_fiberMass K R i)



theorem fiberProfile_log {d N : ℕ} (hd : 0 < d) (hN : 0 < N) :
    (d : ℝ)⁻¹ * fiberProfile K R i (log N - log d) = (fiberSize K R i (N/d) : ℝ) / N := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  rw [fiberProfile, exp_neg, exp_sub, exp_log hN', exp_log hd', Nat.floor_div_natCast,
    Nat.floor_natCast]
  field_simp

theorem mixedProfile_log {N : ℕ} (hN : 0 < N) (P : ℕ → Bool) :
    mixedProfile (colorPrimes K N P i) K R i (log N) = (colorSize K N P R i : ℝ) / N := by
  let f := fun d : ℕ => (d : ℝ)⁻¹ * fiberProfile K R i (log N - log d)
  change (∑' d : Nat.factoredNumbers (colorPrimes K N P i), f d) = _
  rw [_root_.tsum_subtype _ f, tsum_eq_sum (s := colorParts K N P i)]
  · rw [colorSize, Nat.cast_sum, sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hm := (mem_colorParts.mp hd).2
    rw [Set.indicator_of_mem hm]
    exact fiberProfile_log K R i (Nat.pos_of_ne_zero hm.1) hN
  · intro d hd
    by_cases hm : d ∈ Nat.factoredNumbers (colorPrimes K N P i)
    · have hnd : N < d := lt_of_not_ge (fun h => hd (mem_colorParts.mpr ⟨h, hm⟩))
      rw [Set.indicator_of_mem hm]
      unfold f
      rw [fiberProfile_log K R i (Nat.pos_of_ne_zero hm.1) hN, Nat.div_eq_of_lt hnd,
        fiberSize_zero, Nat.cast_zero, zero_div]
    · exact Set.indicator_of_notMem hm f

theorem colorDensity_one {N : ℕ} (hN : 0 < N) (P : ℕ → Bool) :
    colorDensity K N P R i 1 =
      log N * colorSize K N P R i / (N * fiberMass K R i * primeProduct (colorPrimes K N P i)) := by
  rw [colorDensity, mixedDensity, mul_one, mixedProfile_log K R i hN P]
  ring

theorem colorDensity_integral {N : ℕ} (hN : 1 < N) (P : ℕ → Bool) :
    ∫ t : ℝ, colorDensity K N P R i t = 1 :=
  mixedDensity_integral K R i (fun _ hp => (mem_colorPrimes.mp hp).2.1)
    (log_pos (by exact_mod_cast hN))

/-- Exact normalized product. The factor depending only on the new size
is the Mertens product divided by `log N`. -/
theorem colorSize_factor {K N : ℕ} (hKN : K ≤ N) (hN : 1 < N) (P : ℕ → Bool) (R : ℚ → Bool) :
    (colorSize K N P R true : ℝ) * colorSize K N P R false * log N / N^2 =
      mertens N / log N * (fiberMass K R true * fiberMass K R false / mertens K) *
        colorDensity K N P R true 1 * colorDensity K N P R false 1 := by
  have hl : 0 < log N := log_pos (by exact_mod_cast hN)
  have hn : 0 < (N : ℝ) := by positivity
  have hm := mertens_pos K
  have ht := fiberMass_pos K R true
  have hf := fiberMass_pos K R false
  have hpt := colorProduct_pos K N P true
  have hpf := colorProduct_pos K N P false
  have hD := (eq_div_iff hm.ne').mp (colorProduct_mul hKN P)
  rw [colorDensity_one K R true (by omega) P, colorDensity_one K R false (by omega) P, ← hD]
  field_simp

end

end Erdos490

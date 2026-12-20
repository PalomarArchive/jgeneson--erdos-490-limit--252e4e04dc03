module

public import Erdos490.FibersDensity

/-!
# Tail estimate for primes with small logarithm

A direct count of prime divisors bounds the sum of `log p / p`. Exponential
tilting of the Euler product then gives a pointwise bound for the density of
the small-prime part, uniform in the coloring.
-/

@[expose] public section

namespace Erdos490
open Finset Real
noncomputable section

variable {S : Finset ℕ} {r : ℝ}

private theorem sum_log_dvd (hS : ∀ p ∈ S, Nat.Prime p) {m : ℕ} (hm : 0 < m) :
    (∑ p ∈ S with p ∣ m, log p) ≤ log m := by
  have hs : (S.filter (· ∣ m)) ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hS p hp, hd, hm.ne'⟩
  have hd := (prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hs).trans (Nat.prod_primeFactors_dvd m)
  have hp := Nat.pos_of_dvd_of_pos hd hm
  have h := log_le_log (show (0 : ℝ) < ↑(∏ p ∈ S with p ∣ m, p) by exact_mod_cast hp)
    (Nat.cast_le.mpr (Nat.le_of_dvd hm hd))
  rw [Nat.cast_prod, log_prod] at h
  · exact h
  · exact fun p h => Nat.cast_ne_zero.mpr (hS p (mem_filter.mp h).1).ne_zero

private theorem sum_log_floor (hS : ∀ p ∈ S, Nat.Prime p) (M : ℕ) :
    (∑ p ∈ S, (↑(M / p) : ℝ) * log p) ≤ M * log M := by
  calc
    _ = ∑ p ∈ S, ∑ m ∈ Ioc 0 M, if p ∣ m then log p else 0 := by
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]
    _ = ∑ m ∈ Ioc 0 M, ∑ p ∈ S with p ∣ m, log p := by
      rw [sum_comm]
      simp_rw [sum_filter]
    _ ≤ ∑ _m ∈ Ioc 0 M, log M := by
      refine sum_le_sum fun m hm => ?_
      obtain ⟨hm₀, hm⟩ := mem_Ioc.mp hm
      exact (sum_log_dvd hS hm₀).trans (log_le_log (by positivity) (Nat.cast_le.mpr hm))
    _ = _ := by simp

private theorem div_le_twice_floor {p M : ℕ} (hp : 0 < p) (hpM : p ≤ M) :
    (M : ℝ) / p ≤ 2 * ↑(M / p) := by
  have hd : 1 ≤ M / p := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  have hlt : M < (M / p + 1) * p := by
    exact lt_of_not_ge (fun h => (Nat.not_succ_le_self _) ((Nat.le_div_iff_mul_le hp).mpr h))
  have hle : M ≤ 2 * (M / p) * p :=
    hlt.le.trans (Nat.mul_le_mul_right p (by omega))
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < p)]
  exact_mod_cast hle

/-- Elementary harmonic estimate. Each prime is counted once per multiple,
and the product of the distinct prime divisors of an integer divides it. -/
theorem sum_log_prime_div_le (hS : ∀ p ∈ S, Nat.Prime p) (hr : 0 ≤ r)
    (hb : ∀ p ∈ S, log p ≤ r) : (∑ p ∈ S, log p / p) ≤ 2 * r := by
  let M := ⌊exp r⌋₊
  have hM : 1 ≤ M := Nat.le_floor (by simpa using Real.one_le_exp_iff.mpr hr)
  have hpM (p : ℕ) (hp : p ∈ S) : p ≤ M :=
    Nat.le_floor ((log_le_iff_le_exp (Nat.cast_pos.mpr (hS p hp).pos)).mp (hb p hp))
  have hM' : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlog : log M ≤ r := (log_le_iff_le_exp hM').mpr (Nat.floor_le (exp_pos _).le)
  apply le_of_mul_le_mul_left _ hM'
  calc
    _ = ∑ p ∈ S, ((M : ℝ) / p) * log p := by
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ p ∈ S, 2 * ((↑(M / p) : ℝ) * log p) := by
      refine sum_le_sum fun p hp => ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (div_le_twice_floor (hS p hp).pos (hpM p hp))
        (log_nonneg (by exact_mod_cast (hS p hp).one_le))
    _ ≤ _ := by
      rw [← mul_sum]
      linarith [sum_log_floor hS M, mul_le_mul_of_nonneg_left hlog hM'.le]

/-- The reciprocal weights tilted by `exp(log n / r)`. -/
def tilted (r : ℝ) : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹ * exp (log n / r)
  map_one' := by simp
  map_mul' := by
    intro a b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity), add_div, exp_add, mul_inv]
    ring

theorem tilted_apply (r : ℝ) (n : ℕ) : tilted r n = (n : ℝ)⁻¹ * exp (log n / r) := rfl

private theorem tilted_nonneg (r : ℝ) (n : ℕ) : 0 ≤ tilted r n := by
  rw [tilted_apply]
  positivity

private theorem tilted_le {p : ℕ} (hp : p.Prime) (hr : 2 ≤ r) : tilted r p ≤ 3/4 := by
  have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp₀ : 0 < (p : ℝ) := by linarith
  have hlog := log_nonneg (by linarith : 1 ≤ (p : ℝ))
  rw [tilted_apply, inv_mul_le_iff₀ hp₀]
  apply le_of_sq_le_sq _ (by positivity)
  calc
    _ = exp (log p / r + log p / r) := by rw [sq, exp_add]
    _ ≤ exp (log p) := by
      rw [exp_le_exp, ← add_div, div_le_iff₀ (by linarith : 0 < r)]
      nlinarith
    _ ≤ _ := by
      rw [exp_log hp₀]
      nlinarith

private theorem tilted_lt_one (hr : 2 ≤ r) {p : ℕ} (hp : p.Prime) : ‖tilted r p‖ < 1 := by
  rw [Real.norm_of_nonneg (tilted_nonneg _ _)]
  exact (tilted_le hp hr).trans_lt (by norm_num)



private theorem exp_sub_one_le_three_mul {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    exp x - 1 ≤ 3 * x := by
  have h := mul_le_mul_of_nonneg_right (one_sub_le_exp_neg x) (exp_pos x).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  nlinarith [mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hx').trans exp_one_lt_three.le) hx]

private theorem factor_tilt_le {p : ℕ} (hp : p.Prime) (hr : 2 ≤ r) (hb : log p ≤ r) :
    (1 - tilted r p)⁻¹ ≤ (1 - (p : ℝ)⁻¹)⁻¹ * exp (12 / r * (log p / p)) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hr₀ : 0 < r := by linarith
  have hp₀ : (0 : ℝ) < p := by linarith
  have hl := log_nonneg hp'.le
  have hx := div_nonneg hl hr₀.le
  have hd : tilted r p - (p : ℝ)⁻¹ ≤ (3 / r) * (log p / p) := by
    have hm := exp_sub_one_le_three_mul hx ((div_le_one hr₀).mpr hb)
    rw [tilted_apply]
    convert mul_le_mul_of_nonneg_left hm (inv_pos.mpr hp₀).le using 1 <;> ring
  have hd' := tilted_le hp hr
  have h₀ : 0 < 1 - tilted r p := by linarith
  have h₁ : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp')
  have hh : 0 ≤ (3 / r) * (log p / p) := by positivity
  rw [le_inv_mul_iff₀ h₁, ← div_eq_mul_inv, div_le_iff₀ h₀]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp _) h₀.le)
  have hmul : 12 / r * (log p / p) = 4 * (3 / r * (log p / p)) := by ring
  rw [hmul]
  nlinarith [mul_le_mul_of_nonneg_right hd' hh]

theorem hasSum_tilted (hS : ∀ p ∈ S, Nat.Prime p) (hr : 2 ≤ r) :
    HasSum (fun d : Nat.factoredNumbers S => tilted r d) (∏ p ∈ S, (1 - tilted r p)⁻¹) := by
  have h := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (tilted_lt_one hr) S).2
  rw [filter_eq_self.mpr hS] at h
  exact h

theorem tsum_tilted_le (hS : ∀ p ∈ S, Nat.Prime p) (hr : 2 ≤ r)
    (hb : ∀ p ∈ S, log p ≤ r) :
    (∑' d : Nat.factoredNumbers S, tilted r d) ≤ primeProduct S * exp 24 := by
  rw [(hasSum_tilted hS hr).tsum_eq]
  have hr₀ : 0 < r := by linarith
  calc
    _ ≤ ∏ p ∈ S, (1 - (p : ℝ)⁻¹)⁻¹ * exp (12 / r * (log p / p)) := by
      apply prod_le_prod₀ _ (fun p hp => factor_tilt_le (hS p hp) hr (hb p hp))
      intro p hp
      exact inv_nonneg.mpr (by linarith [tilted_le (hS p hp) hr])
    _ ≤ _ := by
      rw [prod_mul_distrib, ← exp_sum, ← mul_sum]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (primeProduct_pos hS).le
      exact (mul_le_mul_of_nonneg_left (sum_log_prime_div_le hS hr₀.le hb)
        (by positivity : 0 ≤ 12 / r)).trans_eq (by field_simp; ring)

theorem fiberProfile_le_tilt (K : ℕ) (R : ℚ → Bool) (i : Bool) (hr : 2 ≤ r) (x : ℝ) :
    fiberProfile K R i x ≤ 2 ^ (K+1).primesBelow.card * exp (-x / r) := by
  by_cases hx : x < 0
  · rw [fiberProfile_zero_of_neg K R i hx]
    positivity
  refine (fiberProfile_le_exp K R i x).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by linarith : 0 < r)]
  nlinarith

theorem mixedProfile_tail (K : ℕ) (R : ℚ → Bool) (i : Bool) (hS : ∀ p ∈ S, Nat.Prime p)
    (hr : 2 ≤ r) (hb : ∀ p ∈ S, log p ≤ r) (x : ℝ) :
    mixedProfile S K R i x ≤
      primeProduct S * exp 24 * (2 ^ (K+1).primesBelow.card * exp (-x/r)) := by
  have hm := (hasSum_tilted hS hr).summable.mul_right
    ((2 : ℝ) ^ (K+1).primesBelow.card * exp (-x/r))
  refine ((mixedProfile_summable K R i hS x).tsum_le_tsum ?_ hm).trans ?_
  · intro d
    refine (mul_le_mul_of_nonneg_left (fiberProfile_le_tilt K R i hr _) (by positivity)).trans_eq ?_
    rw [tilted_apply, show -(x - log (d : ℕ)) / r = log (d : ℕ) / r + -x/r by ring, exp_add]
    ring
  · rw [tsum_mul_right]
    exact mul_le_mul_of_nonneg_right (tsum_tilted_le hS hr hb) (by positivity)

/-- Pointwise tail of the normalized density of the smooth part and the
small-prime part, with `r = √L` in the application. -/
theorem mixedDensity_tail (K : ℕ) (R : ℚ → Bool) (i : Bool) (hS : ∀ p ∈ S, Nat.Prime p)
    (hr : 2 ≤ r) (hb : ∀ p ∈ S, log p ≤ r) {L : ℝ} (hL : 0 < L) (t : ℝ) :
    mixedDensity S K R i L t ≤
      L * exp 24 * (2 ^ (K+1).primesBelow.card * exp (-(L*t)/r)) := by
  have hp := primeProduct_pos hS
  have hm := fiberMass_pos K R i
  have h := mul_le_mul_of_nonneg_left (mixedProfile_tail K R i hS hr hb (L*t))
    (by positivity : 0 ≤ L / (fiberMass K R i * primeProduct S))
  refine h.trans ?_
  have he : L / (fiberMass K R i * primeProduct S) * (primeProduct S * exp 24 *
      (2 ^ (K+1).primesBelow.card * exp (-(L*t)/r))) =
      L / fiberMass K R i * exp 24 * (2 ^ (K+1).primesBelow.card * exp (-(L*t)/r)) := by
    field_simp
  rw [he]
  gcongr
  exact div_le_self hL.le (one_le_fiberMass K R i)

end

end Erdos490

module

public import Erdos490.Maximum

/-!
# The order lower bound

Take all primes above N/32 up to N, and all positive integers up to N/32
on the second side. The fixed denominator lets us use just Chebyshev's
two bounds. For positivity of the eventual limit we do not need a sharp
constant in this construction.
-/

@[expose] public section

namespace Erdos490

open Filter Finset Real

theorem admissible_primes {N m : ℕ} :
    Admissible (N.primesLE \ m.primesLE) (Icc 1 m) := by
  intro p hp b hb q hq d hd h
  obtain ⟨hpN,hpm⟩ := mem_sdiff.mp hp
  have pp := (Nat.mem_primesLE.mp hpN).2
  have pq := (Nat.mem_primesLE.mp (mem_sdiff.mp hq).1).2
  have hpd : ¬ p ∣ d := by
    intro hdiv
    exact hpm (Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (mem_Icc.mp hd).1 hdiv).trans (mem_Icc.mp hd).2, pp⟩)
  have hpq : p ∣ q * d := h ▸ dvd_mul_right p b
  have eq := (Nat.prime_dvd_prime_iff_eq pp pq).mp ((pp.dvd_mul.mp hpq).resolve_right hpd)
  subst q
  exact ⟨rfl, mul_left_cancel₀ pp.ne_zero h⟩

private theorem prime_interval :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) / 4 ≤ ((N.primesLE \ (⌊(N : ℝ) / 32⌋₊).primesLE).card : ℝ) * log N := by
  have hlim : Tendsto (fun N : ℕ => (N : ℝ) / 32) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num) tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 4096,
    hlim.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) one_pos)] with N hN hU
  have hn : (4096 : ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N : ℝ) := by linarith
  have hl : 0 < log N := log_pos (by linarith)
  have hsmall : log ((N : ℝ) + 1) ≤ N / 8 := by
    have h0 : 0 < (N : ℝ) + 1 := by linarith
    have hs := log_le_sub_one_of_pos (sqrt_pos.mpr h0)
    rw [log_sqrt h0.le] at hs
    have hr : √((N : ℝ) + 1) ≤ N / 16 := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [mul_nonneg hp.le (show (0:ℝ) ≤ N - 4096 by linarith)]
    linarith
  have hL := (div_le_iff₀ hl).mp (Chebyshev.pi_ge N)
  have lo : (N : ℝ) / 2 ≤ N.primeCounting * log N := by
    nlinarith [log_two_gt_d9]
  have hfour : log 4 < 2 := by
    rw [show (4:ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have hh : log N ≤ 2 * log ((N : ℝ) / 32) := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← log_pow]
    apply Real.log_le_log hp
    nlinarith [mul_nonneg hp.le (show (0:ℝ) ≤ N - 1024 by linarith)]
  have hp' : 0 < log ((N : ℝ) / 32) := by linarith
  let m := ⌊(N : ℝ) / 32⌋₊
  have up : (m.primeCounting : ℝ) * log N ≤ N / 4 := by
    have u : (m.primeCounting : ℝ) * log ((N : ℝ) / 32) ≤
        (log 4 + 1) * (N / 32 : ℝ) := (le_div_iff₀ hp').mp hU
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) m.primeCounting)]
  have hm : m ≤ N := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (N : ℝ) / 32)).trans
      (by linarith : (N : ℝ) / 32 ≤ N)
  have hs := Nat.primesLE_mono hm
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, sub_mul]
  change _ ≤ (N.primeCounting : ℝ) * log N - m.primeCounting * log N
  linarith

theorem lower_bound :
    ∀ᶠ N : ℕ in atTop, (1 / 256 : ℝ) * N ^ 2 / log N ≤ M N := by
  filter_upwards [eventually_ge_atTop 64, prime_interval] with N hN hc
  have hn : (64 : ℝ) ≤ N := by exact_mod_cast hN
  let m := ⌊(N : ℝ) / 32⌋₊
  have hm : m ≤ N := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (N : ℝ) / 32)).trans
      (by linarith : (N : ℝ) / 32 ≤ N)
  have hm' : (N : ℝ) / 64 ≤ m := by
    have h : (N : ℝ) / 32 < m + 1 := Nat.lt_floor_add_one _
    linarith
  have ha : N.primesLE \ m.primesLE ⊆ Icc 1 N := by
    intro p h
    obtain ⟨hp,pp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp h).1
    exact mem_Icc.mpr ⟨pp.pos, hp⟩
  have hb : Icc 1 m ⊆ Icc 1 N :=
    fun _ h => mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hm⟩
  have hd := le_M ha hb admissible_primes
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hd
  apply le_trans _ hd
  rw [div_le_iff₀ (Real.log_pos (by linarith : (1:ℝ) < N))]
  have h := mul_le_mul hc hm' (by positivity) (by positivity)
  convert h using 1 <;> ring

end Erdos490

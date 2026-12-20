module

public import Erdos490.Blocks
public import Erdos490.Maximum

/-!
# A uniform upper bound for the normalized product

The elementary joint count used for a single block also gives the upper
bound of the right order for the two original sets, once primes above
a fixed cutoff have been separated.
-/

@[expose] public section

namespace Erdos490

open Blocks Real Filter Finset

private lemma subset_divisorsTo {N : ℕ} {U : Finset ℕ} (h : U ⊆ Icc 1 N) :
    U ⊆ divisorsTo N U := by
  intro n hn
  obtain ⟨h1,h2⟩ := mem_Icc.mp (h hn)
  exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨h1,by simpa using h2⟩,n,hn,dvd_refl _⟩

/-- No extremality or admissibility is needed once the primes are separated. -/
lemma separated_count {N K : ℕ} (hK : 0 < K) (hN : 1 ≤ N)
    {U V : Finset ℕ} (hu : U ⊆ Icc 1 N) (hv : V ⊆ Icc 1 N)
    (hs : Separated K U V) :
    (#U : ℝ) * #V * log N ≤ 1600 * (N : ℝ)^2 * √K := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hs' : Separated (16*K) U V := fun p hp hlt ↦ hs p hp (by omega)
  have h := joint_count hK hn (divisors_bounded (by positivity) U)
    (divisors_bounded (by positivity) V) (divisors_closed _ _) (divisors_closed _ _)
    (divisors_separated hs' _)
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hl := log_nonneg hn
  refine le_trans ?_ h
  exact mul_le_mul (mul_le_mul (Nat.cast_le.mpr (card_le_card (subset_divisorsTo hu)))
    (Nat.cast_le.mpr (card_le_card (subset_divisorsTo hv))) (by positivity) (by positivity))
    (Real.log_le_log (by positivity) (le_mul_of_one_le_right (by positivity) hk))
    hl (by positivity)

/-- An elementary proof of Szemerédi's upper bound. -/
theorem upper_bound : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, normalized N ≤ C := by
  obtain ⟨K,hK,hsep⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (separate_large_primes (c := 1) (ε := 1/2) one_pos (by norm_num))).exists
  refine ⟨1 + 6400 * √K, by positivity, ?_⟩
  intro N
  by_cases hN : 1 < N
  · have hl : 0 < log N := log_pos (by exact_mod_cast hN)
    rw [normalized, div_le_iff₀ (by positivity)]
    by_cases h : 1 * (N : ℝ)^2 / log N ≤ M N
    · obtain ⟨A,B,ha,hb,had,hm⟩ := M_attained N
      rw [hm] at h ⊢
      obtain ⟨U,V,hu,hv,hs,hsu,hsv⟩ := hsep N hN A B ha hb had h
      have hc := separated_count hK hN.le (hu.trans ha) (hv.trans hb) hs
      have hp := mul_le_mul hsu hsv (by positivity) (by positivity)
      linarith only [hc, mul_le_mul_of_nonneg_right hp hl.le, sq_nonneg (N : ℝ)]
    have h' := (lt_div_iff₀ hl).mp (lt_of_not_ge h)
    linarith [show 0 ≤ √K * (N : ℝ)^2 by positivity]
  have h : log N = 0 := by
    have : N = 0 ∨ N = 1 := by omega
    rcases this with rfl | rfl <;> simp
  rw [normalized, h, mul_zero, zero_div]
  positivity

end Erdos490

module

public import Erdos490.BlocksLoss

/-!
# Separating large primes by descending blocks

Start at the largest block and lower the cutoff by a factor of sixteen at
each step. This gives a geometric series with ratio one half for the losses.
The constant in the estimate is absolute, with no condition on how large
the original interval is relative to the cutoff.
-/

@[expose] public section

namespace Erdos490

open Finset Filter Real Blocks

/-- Quantitative deletion. The sufficient condition for loss at most `ε`
on each side gives `ε = O_c(K^{-1/4})`. -/
theorem separate_quantitative {c ε : ℝ} (hc : 0 < c) (he : 0 < ε) {K N : ℕ}
    (hK : 0 < K) (hN : 1 < N) {A B : Finset ℕ} (ha : A ⊆ Icc 1 N) (hb : B ⊆ Icc 1 N)
    (had : Admissible A B) (hlower : c * (N : ℝ)^2 / log N ≤ (#A : ℝ) * #B)
    (hcost : 102400 ≤ ε^2 * c * √K) :
    ∃ A' B' : Finset ℕ, A' ⊆ A ∧ B' ⊆ B ∧ Separated K A' B' ∧
      (1 - ε) * (#A : ℝ) ≤ #A' ∧ (1 - ε) * (#B : ℝ) ≤ #B' := by
  by_cases hKN : N ≤ K
  · refine ⟨A,B,Subset.rfl,Subset.rfl,?_,?_,?_⟩
    · intro p _ hp a ha' _ _ hpa _
      obtain ⟨h1,h2⟩ := mem_Icc.mp (ha ha')
      exact (hp.not_ge ((Nat.le_of_dvd h1 hpa).trans (h2.trans hKN)))
    · linarith [show 0 ≤ ε * (#A : ℝ) by positivity]
    · linarith [show 0 ≤ ε * (#B : ℝ) by positivity]
  have hcost' : 102400 ≤ (ε / 2)^2 * c * √(↑(16*K) : ℝ) := by
    rw [Nat.cast_mul, sqrt_mul (by positivity)]
    norm_num
    linarith
  obtain ⟨U,V,hu,hv,hs,hu',hv'⟩ :=
    separate_quantitative hc (half_pos he) (K := 16*K) (by positivity) hN ha hb had hlower hcost'
  have had' : Admissible U V := fun a h1 b h2 c h3 d h4 ↦
    had a (hu h1) b (hv h2) c (hu h3) d (hv h4)
  have hl : 0 < log N := log_pos (by exact_mod_cast hN)
  have hpos : 0 < (#A : ℝ) * #B := lt_of_lt_of_le (by positivity) hlower
  have hpa : 0 < (#A : ℝ) := pos_of_mul_pos_left hpos (by positivity)
  have hpb : 0 < (#B : ℝ) := pos_of_mul_pos_right hpos (by positivity)
  obtain ⟨U',V',hu'',hv'',hs',hu₁,hv₁⟩ :=
    clear_block hK (le_of_not_ge hKN) hN (hu.trans ha) (hv.trans hb) had' hs
      hpa hpb hlower (half_pos he).le (by linarith)
  exact ⟨U',V',hu''.trans hu,hv''.trans hv,hs',by linarith,by linarith⟩
termination_by N - K
decreasing_by omega

/-- Every sufficiently large cutoff works uniformly for all pairs satisfying
a fixed lower bound of the right order. -/
theorem separate_large_primes {c : ℝ} (hc : 0 < c) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ N : ℕ, 1 < N → ∀ A B : Finset ℕ,
      A ⊆ Icc 1 N → B ⊆ Icc 1 N → Admissible A B →
      c * (N : ℝ)^2 / log N ≤ (#A : ℝ) * #B →
      ∃ A' B' : Finset ℕ, A' ⊆ A ∧ B' ⊆ B ∧ Separated K A' B' ∧
        (1 - ε) * (#A : ℝ) ≤ #A' ∧ (1 - ε) * (#B : ℝ) ≤ #B' := by
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop ⌈(102400 / (ε^2 * c))^2⌉₊]
    with K hK hk
  intro N hN A B ha hb had hlower
  apply separate_quantitative hc he hK hN ha hb had hlower
  rw [mul_comm (ε^2 * c), ← div_le_iff₀ (by positivity)]
  exact Real.le_sqrt_of_sq_le ((Nat.le_ceil _).trans (Nat.cast_le.mpr hk))

end Erdos490

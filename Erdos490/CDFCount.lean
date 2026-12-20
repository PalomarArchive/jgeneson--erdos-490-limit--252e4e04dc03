module

public import Erdos490.FibersTail

/-!
# A uniform bound for integers whose primes lie in a finite set

For n ≤ exp x, write x as log n + (x - log n). For the first part sum the
divisor formula for log n. When n = d q, the von Mangoldt sum over q saves a
factor exp (-(x - log d) / r) if all allowed primes are at most exp r. The
second part satisfies the same bound directly. This removes the factor x
from the estimate obtained by exponential tilting alone.
-/

@[expose] public section

namespace Erdos490
open Finset Real
open scoped ArithmeticFunction
noncomputable section

variable {S : Finset ℕ} {r x : ℝ}

/-- Numbers up to exp x with all prime divisors in S. -/
def factoredUpTo (S : Finset ℕ) (x : ℝ) : Finset ℕ :=
  (Ioc 0 ⌊exp x⌋₊).filter fun n ↦ n ∈ Nat.factoredNumbers S

lemma mem_factoredUpTo {n : ℕ} :
    n ∈ factoredUpTo S x ↔ n ∈ Nat.factoredNumbers S ∧ (n : ℝ) ≤ exp x := by
  rw [factoredUpTo, mem_filter, mem_Ioc, Nat.le_floor_iff (exp_pos x).le]
  exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨Nat.pos_of_ne_zero h.1.1, h.2⟩, h.1⟩⟩

private lemma psi_bound (y : ℝ) (hy : 0 ≤ y) : Chebyshev.psi y ≤ 7 * y := by
  refine (Chebyshev.psi_le_const_mul_self hy).trans (mul_le_mul_of_nonneg_right ?_ hy)
  linarith [log_le_sub_one_of_pos (show 0 < (4 : ℝ) by norm_num)]

private lemma psi_small_primes (hb : ∀ p ∈ S, log p ≤ r) (hx : 0 ≤ x) :
    (∑ n ∈ factoredUpTo S x, Λ n) ≤ 7 * exp r + 2 * exp (x / 2) * x := by
  rw [← sum_filter_add_sum_filter_not _ Nat.Prime]
  apply add_le_add
  · refine le_trans ?_ (psi_bound (exp r) (exp_pos _).le)
    unfold Chebyshev.psi
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ ↦ by simp)
    intro p hp
    obtain ⟨hp, hprime⟩ := mem_filter.mp hp
    have hd := Nat.mem_factoredNumbers'.mp (mem_factoredUpTo.mp hp).1 p hprime (dvd_refl p)
    exact mem_Ioc.mpr ⟨hprime.pos, Nat.le_floor
      ((log_le_iff_le_exp (Nat.cast_pos.mpr hprime.pos)).mp (hb p hd))⟩
  · have he := (le_abs_self _).trans (Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log
      (one_le_exp_iff.mpr hx))
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, ← exp_half, log_exp] at he
    refine le_trans ?_ he
    exact sum_le_sum_of_subset_of_nonneg
      (filter_subset_filter _ (filter_subset _ _)) (fun _ _ _ ↦ by simp)

private lemma quarter_le (hr : 4 ≤ r) (hx : 0 ≤ x) : x / r ≤ x / 4 :=
  div_le_div_of_nonneg_left hx (by norm_num) hr

private lemma psi_tilt (hr : 4 ≤ r) (hb : ∀ p ∈ S, log p ≤ r) (hx : 0 ≤ x) :
    (∑ n ∈ factoredUpTo S x, Λ n) ≤ (7 * exp 2 + 15) * exp (x - x / r) := by
  by_cases h : x ≤ 2 * r
  · have h' : x / r ≤ 2 := (div_le_iff₀ (by linarith : 0 < r)).mpr h
    have he : exp x ≤ exp 2 * exp (x - x / r) := by
      rw [← exp_add, exp_le_exp]
      linarith
    refine le_trans ?_ ((psi_bound (exp x) (exp_pos _).le).trans ?_)
    · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ by simp)
    · nlinarith only [he, exp_pos (x - x / r)]
  · have hq := quarter_le hr hx
    have h1 : exp r ≤ exp (x - x / r) := exp_le_exp.mpr (by linarith)
    have h2 : 2 * exp (x / 2) * x ≤ 8 * exp (x - x / r) := by
      calc
        _ ≤ 2 * exp (x / 2) * (4 * exp (x / 4)) :=
          mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (x / 4)]) (by positivity)
        _ = 8 * exp (x / 2 + x / 4) := by rw [exp_add]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
    refine (psi_small_primes hb hx).trans ?_
    nlinarith only [h1, h2, mul_pos (exp_pos 2) (exp_pos (x - x / r))]

private lemma log_le_tilt (hr : 4 ≤ r) (hx : 0 ≤ x) :
    x ≤ 2 * exp (x - x / r) := by
  have h : exp (x / 2) ≤ exp (x - x / r) :=
    exp_le_exp.mpr (by linarith [quarter_le hr hx])
  linarith [add_one_le_exp (x / 2)]

private lemma exp_tilt {d : ℕ} (hd : 0 < d) :
    exp (x - log d - (x - log d) / r) = exp (x - x / r) * tilted r d := by
  have h : x - log d - (x - log d) / r = x - x / r + (-log d + log d / r) := by ring
  rw [h, exp_add, exp_add, exp_neg, exp_log (Nat.cast_pos.mpr hd), tilted_apply]


/-- Reindex each contribution Λ(q) at n by (n/q,q). Both factors have
their prime divisors in S. -/
private lemma log_sum_le (S : Finset ℕ) (x : ℝ) :
    (∑ n ∈ factoredUpTo S x, log n) ≤
      ∑ d ∈ factoredUpTo S x, ∑ q ∈ factoredUpTo S (x - log d), Λ q := by
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z ↦ ⟨z.1 / z.2, z.2⟩
  let U := (factoredUpTo S x).sigma fun n ↦ Nat.divisors n
  let V := (factoredUpTo S x).sigma fun d ↦ factoredUpTo S (x - log d)
  have hm : U.image f ⊆ V := by
    apply image_subset_iff.mpr
    rintro ⟨n,q⟩ h
    obtain ⟨hn,hq⟩ := mem_sigma.mp h
    obtain ⟨hn,hx⟩ := mem_factoredUpTo.mp hn
    have hq' := (Nat.mem_divisors.mp hq).1
    have hd := Nat.mem_factoredNumbers_of_dvd hn (Nat.div_dvd_of_dvd hq')
    refine mem_sigma.mpr ⟨mem_factoredUpTo.mpr ⟨hd, (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hx⟩,
      mem_factoredUpTo.mpr ⟨Nat.mem_factoredNumbers_of_dvd hn hq', ?_⟩⟩
    have hpos := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hd.1)
    change (q : ℝ) ≤ exp (x - log (n / q : ℕ))
    rw [exp_sub, exp_log hpos, le_div_iff₀ hpos, ← Nat.cast_mul, Nat.mul_div_cancel' hq']
    exact hx
  have hi : Set.InjOn f ↑U := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    have hbd : b = d := congrArg (fun z : (Σ _ : ℕ, ℕ) ↦ z.2) he
    subst d
    have he' : a / b = c / b := congrArg Sigma.fst he
    have eq : a = c := by
      have hb : b ∣ a := (Nat.mem_divisors.mp (mem_sigma.mp ha).2).1
      have hd : b ∣ c := (Nat.mem_divisors.mp (mem_sigma.mp hc).2).1
      rw [← Nat.mul_div_cancel' hb, he', Nat.mul_div_cancel' hd]
    rw [eq]
  have h := sum_le_sum_of_injOn (f := fun z ↦ Λ z.2) (g := fun z ↦ Λ z.2)
    f hi hm (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ by simp)
  simpa only [U, V, sum_sigma, ArithmeticFunction.vonMangoldt_sum] using h

private lemma tilted_partial (hS : ∀ p ∈ S, Nat.Prime p) (hr : 4 ≤ r)
    (hb : ∀ p ∈ S, log p ≤ r) (x : ℝ) :
    (∑ d ∈ factoredUpTo S x, tilted r d) ≤ primeProduct S * exp 24 := by
  have hr' : 2 ≤ r := by linarith
  refine le_trans ?_ (tsum_tilted_le hS hr' hb)
  rw [factoredUpTo, ← sum_subtype_eq_sum_filter (tilted r)]
  exact (hasSum_tilted hS hr').summable.sum_le_tsum _ fun d _ ↦ by
    rw [tilted_apply]
    positivity

/-- A bound uniform in the allowed primes and in the cutoff r ≥ 4. -/
theorem factoredUpTo_count (hS : ∀ p ∈ S, Nat.Prime p) (hr : 4 ≤ r)
    (hb : ∀ p ∈ S, log p ≤ r) (x : ℝ) :
    (↑(factoredUpTo S x).card : ℝ) * x ≤
      (7 * exp 2 + 17) * exp (x - x / r) * (primeProduct S * exp 24) := by
  have he : (↑(factoredUpTo S x).card : ℝ) * x =
      (∑ n ∈ factoredUpTo S x, log n) + ∑ d ∈ factoredUpTo S x, (x - log d) := by
    rw [← sum_add_distrib]
    simp
  rw [he]
  refine (add_le_add_left (log_sum_le S x) _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilted_partial hS hr hb x) (by positivity))
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun d hd ↦ ?_
  obtain ⟨hd, hdx⟩ := mem_factoredUpTo.mp hd
  have hd' := Nat.pos_of_ne_zero hd.1
  have hy := sub_nonneg.mpr ((log_le_iff_le_exp (Nat.cast_pos.mpr hd')).mpr hdx)
  refine (add_le_add (psi_tilt hr hb hy) (log_le_tilt hr hy)).trans_eq ?_
  rw [exp_tilt hd']
  ring

end
end Erdos490

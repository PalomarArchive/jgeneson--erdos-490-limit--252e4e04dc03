module

public import Erdos490.Basic

/-!
# Counting pairs with disjoint large prime factors

We only need a bound with a saving over the trivial linear dependence on the
cutoff. A log-weighted count using Chebyshev's estimate reduces the question
to harmonic sums. Removing multiples of each odd number in turn costs at
most the square root of the cutoff, up to an absolute constant.
-/

@[expose] public section

open Finset Real
open scoped ArithmeticFunction

namespace Erdos490.Blocks

/-- All members are positive and at most `x`. -/
def BoundedBy (x : ℝ) (U : Finset ℕ) : Prop := ∀ n ∈ U, 0 < n ∧ (n : ℝ) ≤ x

/-- Every divisor of a member belongs to the set. -/
def ClosedUnderDivisors (U : Finset ℕ) : Prop := ∀ n ∈ U, ∀ d : ℕ, d ∣ n → d ∈ U

noncomputable def weight (U : Finset ℕ) : ℝ := ∑ n ∈ U, (n : ℝ)⁻¹

lemma weight_nonneg (U : Finset ℕ) : 0 ≤ weight U := by
  unfold weight
  positivity

variable {U V : Finset ℕ} {x : ℝ}

lemma BoundedBy.subset (h : BoundedBy x U) (hs : V ⊆ U) : BoundedBy x V :=
  fun n hn ↦ h n (hs hn)

lemma BoundedBy.card_le (h : BoundedBy x U) (hx : 0 ≤ x) : (#U : ℝ) ≤ x := by
  have hs : U ⊆ Ioc 0 ⌊x⌋₊ := fun n hn ↦ mem_Ioc.mpr ⟨(h n hn).1, Nat.le_floor (h n hn).2⟩
  have hc := card_le_card hs
  simp only [Nat.card_Ioc, tsub_zero] at hc
  exact (Nat.cast_le.mpr hc).trans (Nat.floor_le hx)

private lemma weighted_injection {α β : Type*} {s : Finset α} {t : Finset β}
    (f : α → β) (g : β → ℝ) (h : Set.MapsTo f s t) (hi : Set.InjOn f s)
    (hg : ∀ b, 0 ≤ g b) : ∑ a ∈ s, g (f a) ≤ ∑ b ∈ t, g b := by
  classical
  rw [← sum_image hi]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr fun _ ha ↦ h ha)
    (fun b _ _ ↦ hg b)

/-- With no common prime factors, the pair can be recovered from its product. -/
private lemma disjoint_weight (hx : 1 ≤ x) (hu : BoundedBy x U) (hv : BoundedBy x V)
    (hs : Separated 1 U V) : weight U * weight V ≤ 1 + log (x ^ 2) := by
  have hc : ∀ a ∈ U, ∀ b ∈ V, Nat.Coprime a b := fun a ha b hb ↦
    Nat.coprime_of_dvd fun p hp ↦ hs p hp hp.one_lt a ha b hb
  let f : ℕ × ℕ → ℕ := fun z ↦ z.1 * z.2
  have hinj : Set.InjOn f ↑(U ×ˢ V) := by
    rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd (he : a * b = c * d)
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    obtain ⟨hc',hd⟩ := mem_product.mp hcd
    have hac : a = c := Nat.dvd_antisymm
      ((hc a ha d hd).dvd_of_dvd_mul_right (he ▸ dvd_mul_right a b))
      ((hc c hc' b hb).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right c d))
    subst c
    exact Prod.ext rfl (Nat.eq_of_mul_eq_mul_left (hu a ha).1 he)
  have hm : Set.MapsTo f ↑(U ×ˢ V) ↑(Icc 1 ⌊x ^ 2⌋₊) := by
    rintro ⟨a,b⟩ hab
    obtain ⟨ha,hb⟩ := mem_product.mp hab
    refine mem_Icc.mpr ⟨Nat.mul_pos (hu a ha).1 (hv b hb).1, Nat.le_floor ?_⟩
    change ((a * b : ℕ) : ℝ) ≤ x ^ 2
    rw [Nat.cast_mul, sq]
    exact mul_le_mul (hu a ha).2 (hv b hb).2 (by positivity) (by linarith)
  have hw := weighted_injection f (fun m : ℕ ↦ (m : ℝ)⁻¹) hm hinj (fun _ ↦ by positivity)
  simp only [sum_product, f, Nat.cast_mul, mul_inv] at hw
  rw [weight, weight, sum_mul_sum]
  refine hw.trans ?_
  have hh := harmonic_floor_le_one_add_log (x ^ 2) (one_le_pow₀ hx)
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using hh

private def avoid (p : ℕ) (U : Finset ℕ) := U.filter fun n ↦ ¬ p ∣ n

private lemma avoid_closed (h : ClosedUnderDivisors U) (p : ℕ) :
    ClosedUnderDivisors (avoid p U) := by
  intro n hn d hd
  obtain ⟨hn, hn'⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨h n hn d hd, fun hpd ↦ hn' (dvd_trans hpd hd)⟩

/-- Dividing multiples of `p` by `p` gives an injection back into `U`. -/
private lemma avoid_weight (h : ClosedUnderDivisors U) {p : ℕ} (hp : 0 < p) :
    ((p : ℝ) - 1) * weight U ≤ p * weight (avoid p U) := by
  let W := U.filter (p ∣ ·)
  have hm : Set.MapsTo (· / p) (↑W : Set ℕ) ↑U := by
    intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    exact h n hn _ (Nat.div_dvd_of_dvd hd)
  have hi : Set.InjOn (· / p) (↑W : Set ℕ) := by
    intro a ha b hb he
    rw [← Nat.mul_div_cancel' (mem_filter.mp ha).2, ← Nat.mul_div_cancel' (mem_filter.mp hb).2]
    exact congrArg (p * ·) he
  have hw : (p : ℝ) * weight W ≤ weight U := by
    refine le_trans ?_ (weighted_injection _ (fun m : ℕ ↦ (m : ℝ)⁻¹) hm hi (fun _ ↦ by positivity))
    rw [weight, mul_sum]
    apply le_of_eq
    refine sum_congr rfl fun n hn ↦ ?_
    rw [Nat.cast_div (mem_filter.mp hn).2 (by positivity : (p : ℝ) ≠ 0), inv_div, div_eq_mul_inv]
  have hs : weight W + weight (avoid p U) = weight U :=
    sum_filter_add_sum_filter_not U (p ∣ ·) _
  linarith [congrArg (fun r : ℝ ↦ (p : ℝ) * r) hs]

private lemma odd_factor {a : ℝ} (ha : 1 ≤ a) :
    (a + 2) * √a ≤ (a + 1) * √(a + 2) := by
  have h : 0 ≤ a := by linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, sq_sqrt h, sq_sqrt (by positivity)]
  nlinarith

/-- Remove multiples of 2, then of the odd numbers up to `2*k+1`. -/
private lemma joint_weight (hx : 1 ≤ x) (k : ℕ) (hu : BoundedBy x U) (hv : BoundedBy x V)
    (du : ClosedUnderDivisors U) (hs : Separated (2*k+2) U V) :
    weight U * weight V ≤ 2 * √(2*(k : ℝ)+1) * (1 + log (x ^ 2)) := by
  induction k generalizing U with
  | zero =>
    have hs' : Separated 1 (avoid 2 U) V := by
      intro p hp hlt a ha b hb hpa hpb
      obtain ⟨ha, ha'⟩ := mem_filter.mp ha
      by_cases he : p = 2
      · exact ha' (he ▸ hpa)
      exact hs p hp (by omega) a ha b hb hpa hpb
    have h := disjoint_weight hx (hu.subset (filter_subset _ _)) hv hs'
    have h' := avoid_weight du (show 0 < 2 by decide)
    change weight (avoid 2 U) * weight V ≤ 1 + log (x ^ 2) at h
    norm_num at h h' ⊢
    linarith! [mul_le_mul_of_nonneg_right h' (weight_nonneg V)]
  | succ k ih =>
    let p := 2*k+3
    have hs' : Separated (2*k+2) (avoid p U) V := by
      intro q hq hlt a ha b hb hqa hqb
      obtain ⟨ha, ha'⟩ := mem_filter.mp ha
      have hne : q ≠ p := fun he ↦ ha' (he ▸ hqa)
      have hne' : q ≠ 2 * (k+2) := fun he ↦
        Nat.not_prime_mul (by decide : 2 ≠ 1) (by omega : k+2 ≠ 1) (he ▸ hq)
      exact hs q hq (by omega) a ha b hb hqa hqb
    have hv' := weight_nonneg V
    have hr := ih (hu.subset (filter_subset _ _)) (avoid_closed du p) hs'
    have h' := avoid_weight du (show 0 < p by omega)
    have hp : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    have hodd : p * √(2*(k : ℝ)+1) ≤ ((p : ℝ)-1) * √(2*(k.succ : ℝ)+1) := by
      convert odd_factor (a := 2*(k : ℝ)+1) (by simp) using 2 <;> simp [p] <;> ring_nf
    have hl := Real.log_nonneg (one_le_pow₀ (n := 2) hx)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hp)
    linarith! only [mul_le_mul_of_nonneg_right h' hv',
      mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ (p : ℝ)),
      mul_le_mul_of_nonneg_right hodd (show 0 ≤ 1 + log (x^2) by linarith)]

/-- Reindex the divisor formula for the logarithm using `n = d*m`. -/
private lemma log_sum (hx : 1 ≤ x) (hu : BoundedBy x U) (du : ClosedUnderDivisors U) :
    ∑ n ∈ U, log n ≤ 7 * x * weight U := by
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z ↦ ⟨z.1 / z.2, z.2⟩
  let S := U.sigma (fun n ↦ Nat.divisors n)
  let T := U.sigma (fun m ↦ Ioc 0 ⌊x / m⌋₊)
  have hm : Set.MapsTo f ↑S ↑T := by
    rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    obtain ⟨hd',hn'⟩ := Nat.mem_divisors.mp hd
    have hm := du _ hn _ (Nat.div_dvd_of_dvd hd')
    refine mem_sigma.mpr ⟨hm, mem_Ioc.mpr ⟨Nat.pos_of_mem_divisors hd, Nat.le_floor ?_⟩⟩
    change (d : ℝ) ≤ x / ↑(n / d)
    rw [le_div_iff₀ (Nat.cast_pos.mpr (hu _ hm).1), ← Nat.cast_mul, Nat.mul_div_cancel' hd']
    exact (hu _ hn).2
  have hi : Set.InjOn f ↑S := by
    rintro ⟨a,b⟩ ha ⟨c,d⟩ hc he
    have hbd : b = d := congrArg (fun z : (Σ _ : ℕ, ℕ) ↦ z.2) he
    subst d
    have he' : a / b = c / b := congrArg Sigma.fst he
    have eq : a = c := by
      have hb : b ∣ a := (Nat.mem_divisors.mp (mem_sigma.mp ha).2).1
      have hd : b ∣ c := (Nat.mem_divisors.mp (mem_sigma.mp hc).2).1
      rw [← Nat.mul_div_cancel' hb, he', Nat.mul_div_cancel' hd]
    rw [eq]
  have h := weighted_injection f (fun z ↦ Λ z.2) hm hi (fun _ ↦ by simp)
  simp only [S, T, sum_sigma, f, ArithmeticFunction.vonMangoldt_sum] at h
  refine h.trans ?_
  rw [weight, mul_sum]
  refine sum_le_sum fun n _ ↦ ?_
  have hx' : 0 ≤ x := by linarith
  refine (Chebyshev.psi_le_const_mul_self (show 0 ≤ x / n by positivity)).trans ?_
  calc
    _ ≤ 7 * (x / n) := by
      gcongr
      linarith [log_le_sub_one_of_pos (show 0 < (4 : ℝ) by norm_num)]
    _ = _ := by rw [div_eq_mul_inv, mul_assoc]

/-- A divisor-closed set satisfies the elementary upper bound sieve estimate. -/
lemma count_weight (hx : 1 ≤ x) (hu : BoundedBy x U) (du : ClosedUnderDivisors U) :
    (#U : ℝ) * (1 + log x) ≤ 8 * x * weight U := by
  have h : (#U : ℝ) * (1 + log x) ≤ (∑ n ∈ U, log n) + x * weight U := by
    rw [weight, mul_sum, ← sum_add_distrib, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun n hn ↦ ?_
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (hu _ hn).1
    have hx' : 0 < x := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hx' hn')
    rw [log_div hx'.ne' hn'.ne', div_eq_mul_inv] at h
    linarith
  linarith [log_sum hx hu du]


/-- A joint count for the quotient sets in a block `(K,16 K]`. -/
lemma joint_count {K : ℕ} (hK : 0 < K) (hx : 1 ≤ x)
    (hu : BoundedBy x U) (hv : BoundedBy x V)
    (du : ClosedUnderDivisors U) (dv : ClosedUnderDivisors V)
    (hs : Separated (16*K) U V) :
    (#U : ℝ) * #V * log (x * K) ≤ 1600 * x^2 * √K := by
  have hl := log_nonneg hx
  have hx' : 0 < x := by linarith
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hw : weight U * weight V ≤ 20 * √K * (1 + log x) := by
    have hs' : Separated (2*(8*K)+2) U V :=
      fun p hp hlt ↦ hs p hp (by omega)
    have h := joint_weight hx (8*K) hu hv du hs'
    rw [Real.log_pow, Nat.cast_mul] at h
    push_cast at h
    have hsq : √(2 * (8 * (K : ℝ)) + 1) ≤ 5 * √K := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [sq_sqrt (by positivity), mul_pow, sq_sqrt (by positivity)]
      linarith
    refine h.trans ?_
    calc
      _ ≤ 2 * (5 * √K) * (2 * (1 + log x)) := by gcongr; linarith
      _ = _ := by ring
  have hcount : (#U : ℝ) * #V * (1 + log x) ≤ 1280 * x^2 * √K := by
    have hc := mul_le_mul (count_weight hx hu du) (count_weight hx hv dv)
      (by positivity) (by have := weight_nonneg U; positivity)
    apply le_of_mul_le_mul_right _ (show 0 < 1 + log x by positivity)
    linarith only [hc, mul_le_mul_of_nonneg_left hw (sq_nonneg x)]
  have htriv : (#U : ℝ) * #V ≤ x^2 := by
    rw [sq]
    exact mul_le_mul (hu.card_le hx'.le) (hv.card_le hx'.le) (by positivity) hx'.le
  have hlog : log K ≤ 2 * √K := by
    rw [sqrt_eq_rpow]
    linarith [Real.log_le_rpow_div (x := K) (ε := 1/2) (by positivity) (by norm_num)]
  rw [log_mul hx'.ne' (by positivity)]
  linarith only [hcount, mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ #U * (#V : ℝ)),
    mul_le_mul_of_nonneg_right htriv (Real.sqrt_nonneg K),
    show (0 : ℝ) ≤ #U * (#V : ℝ) by positivity, show 0 ≤ x^2 * √K by positivity]

end Erdos490.Blocks

module

public import Erdos490.FibersWeights

/-!
# Prime reciprocal sums and normalizing products

We use the elementary estimates for the logarithm of the factorial and the
Chebyshev function to bound the error in the log-weighted reciprocal sum.
Discrete partial summation then gives convergence of the normalizing factor.
-/

@[expose] public section

namespace Erdos490.Primes

open Real Finset Filter
open scoped ArithmeticFunction Topology

noncomputable section

/-- Counting the multiples of each divisor in the sum of logarithms. -/
theorem sum_log_floor (N : ℕ) :
    ∑ n ∈ Ioc 0 N, log n = ∑ d ∈ Ioc 0 N, (↑(N / d) : ℝ) * Λ d := by
  calc
    _ = ∑ n ∈ Ioc 0 N, ∑ d ∈ Ioc 0 N, if d ∣ n then Λ d else 0 := by
      refine sum_congr rfl fun n hn => ?_
      have h := mem_Ioc.mp hn
      rw [← sum_filter, ← ArithmeticFunction.vonMangoldt_sum]
      have he : n.divisors = (Ioc 0 N).filter (· ∣ n) := by
        ext d
        simp only [Nat.mem_divisors, mem_filter, mem_Ioc]
        exact ⟨fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 h.1,
          (Nat.le_of_dvd h.1 hd.1).trans h.2⟩, hd.1⟩,
          fun hd => ⟨hd.2, h.1.ne'⟩⟩
      rw [he]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d hd => ?_
      rw [← sum_filter, sum_const, Nat.Ioc_filter_dvd_card_eq_div, nsmul_eq_mul]

/-- The first Mertens estimate, in its von Mangoldt form. -/
theorem first_mertens {N : ℕ} (hN : 0 < N) :
    |(∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) - log N| ≤ log 4 + 4 := by
  have h : 0 < (N : ℝ) := by exact_mod_cast hN
  have ha : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have le : ∑ d ∈ Ioc 0 N, log d ≤
      (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) := by
    rw [sum_log_floor, mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd' : 0 < (d : ℝ) := by exact_mod_cast (mem_Ioc.mp hd).1
    rw [← mul_div_assoc, mul_comm (N:ℝ), mul_comm _ (Λ d), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le ArithmeticFunction.vonMangoldt_nonneg
  have ge : (N : ℝ) * (∑ d ∈ Ioc 0 N, Λ d / (d : ℝ)) ≤
      (∑ d ∈ Ioc 0 N, log d) + Chebyshev.psi N := by
    rw [Chebyshev.psi, Nat.floor_natCast, sum_log_floor, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun d hd => ?_
    have hdn := (mem_Ioc.mp hd).1
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hdn
    have hx : (N : ℝ) / d ≤ ↑(N/d) + (1 : ℝ) := by
      apply (div_le_iff₀ hd').mpr
      exact_mod_cast (Nat.div_lt_iff_lt_mul hdn).mp (Nat.lt_succ_self (N/d)) |>.le
    convert mul_le_mul_of_nonneg_right hx (ArithmeticFunction.vonMangoldt_nonneg (n := d)) using 1 <;> ring
  have hup := Real.sum_log_le' ha
  rw [Nat.floor_natCast] at hup
  have hup' := Chebyshev.psi_le_const_mul_self h.le
  have hl := Real.le_sum_log_nat N
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ h
    have := mul_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 4)) h.le
    nlinarith
  · apply le_of_mul_le_mul_left _ h
    linarith

private def nonprime (n : ℕ) := (if n.Prime then 0 else Λ n) / (n : ℝ)

private theorem nonprime_summable : Summable nonprime := by
  have hs := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)
  unfold nonprime
  simpa [ ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
    Subsingleton.elim (α := ZMod 1) _ 0] using hs


open ArithmeticFunction hiding log id

/-- Error term for the sum of `log p / p`. -/
def weightedError (N : ℕ) : ℝ := (∑ p ∈ N.primesLE, log p / p) - log N

/-- Error term for the sum of prime reciprocals. -/
def reciprocalError (N : ℕ) : ℝ := (∑ p ∈ N.primesLE, (p : ℝ)⁻¹) - log (log N)

theorem weightedError_bounded :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 0 < N → |weightedError N| ≤ C := by
  have hnon : ∀ n, 0 ≤ nonprime n := by
    intro n
    unfold nonprime
    split
    · simp
    · exact div_nonneg vonMangoldt_nonneg (by positivity)
  let D := ∑' n, nonprime n
  have hd : 0 ≤ D := tsum_nonneg hnon
  refine ⟨log 4 + 4 + D, by positivity, ?_⟩
  intro N hN
  have hsplit : ∑ d ∈ Ioc 0 N, Λ d / (d : ℝ) =
      (∑ p ∈ N.primesLE, log p / p) + ∑ n ∈ Ioc 0 N, nonprime n := by
    have hfilter : N.primesLE = (Ioc 0 N).filter Nat.Prime := by
      ext d
      simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
      exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
    rw [hfilter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    by_cases hp : n.Prime
    · simp [hp, nonprime, vonMangoldt_apply_prime hp]
    · simp [hp, nonprime]
  have hs := abs_le.mp (first_mertens hN)
  rw [hsplit] at hs
  have h₀ : 0 ≤ ∑ n ∈ Ioc 0 N, nonprime n := sum_nonneg (fun n _ => hnon n)
  have h₁ : ∑ n ∈ Ioc 0 N, nonprime n ≤ D :=
    nonprime_summable.sum_le_tsum _ (fun n _ => hnon n)
  unfold weightedError
  rw [abs_le]
  constructor <;> linarith

/-- One step of partial summation. -/
lemma weighted_step (N : ℕ) :
    weightedError (N + 1) - weightedError N + (log (N+1) - log N) =
      log (N+1) * (reciprocalError (N+1) - reciprocalError N + (log (log (N+1)) - log (log N))) := by
  unfold weightedError reciprocalError
  have hm : N+1 ∉ N.primesLE := by simp [Nat.mem_primesLE]
  rw [Nat.primesLE_succ]
  split
  · rw [sum_insert hm, sum_insert hm]
    push_cast
    ring
  · push_cast
    ring


private def remainder (z : ℝ) (N : ℕ) :=
  reciprocalError N - (weightedError N - z) / log N

/-- Subtract the boundary term in partial summation. -/
private lemma remainder_step {N : ℕ} (hN : 2 ≤ N) {z C δ : ℝ}
    (he : |weightedError N - z| ≤ C) (hd : (N : ℝ)⁻¹ ≤ δ) :
    |remainder z (N+1) - remainder z N| ≤
      (C + δ) * ((log (N:ℝ))⁻¹ - (log (↑(N+1):ℝ))⁻¹) := by
  have hx : 1 < (N : ℝ) := by exact_mod_cast hN
  have hn : 0 < (N : ℝ) := by linarith
  have hl := log_pos hx
  have hs : log N < log ((N:ℝ)+1) := log_lt_log hn (by linarith)
  have hy := hl.trans hs
  have hdiff := sub_nonneg.mpr (one_div_le_one_div_of_le hl hs.le)
  simp only [one_div] at hdiff
  have hδ : 0 ≤ δ := (inv_pos.mpr hn).le.trans hd
  have hstep : log ((N:ℝ)+1) - log N ≤ δ := by
    rw [← log_div (by positivity) hn.ne']
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    convert hd using 1
    field_simp
    ring
  let x := log (N : ℝ)
  let y := log ((N : ℝ)+1)
  have h₁ : (y-x) / y ≤ log y - log x := by
    rw [← log_div hy.ne' hl.ne']
    convert one_sub_inv_le_log_of_pos (div_pos hy hl) using 1
    rw [inv_div]
    dsimp only [x,y]
    field_simp
  have h₂ : log y - log x ≤ (y-x) / x := by
    rw [← log_div hy.ne' hl.ne']
    convert log_le_sub_one_of_pos (div_pos hy hl) using 1
    dsimp only [x,y]
    field_simp
  have ha := weighted_step N
  have heq : remainder z (N+1) - remainder z N =
      (weightedError N-z)*(x⁻¹-y⁻¹) + ((y-x)/y - (log y - log x)) := by
    unfold remainder
    rw [Nat.cast_add_one]
    dsimp only [x,y]
    rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv]
    have hm := congrArg (fun t : ℝ => t * (log ((N:ℝ)+1))⁻¹) ha
    rw [mul_comm (log ((N:ℝ)+1)) _, mul_inv_cancel_right₀ hy.ne'] at hm
    linear_combination -hm
  rw [heq, Nat.cast_add_one]
  change _ ≤ (C + δ) * (x⁻¹-y⁻¹)
  have hh : |(y-x)/y - (log y - log x)| ≤ δ*(x⁻¹-y⁻¹) := by
    rw [abs_of_nonpos (sub_nonpos.mpr h₁)]
    have hb := mul_le_mul_of_nonneg_right hstep hdiff
    change (y-x)*(x⁻¹-y⁻¹) ≤ δ*(x⁻¹-y⁻¹) at hb
    rw [div_eq_mul_inv] at h₂ ⊢
    linarith
  rw [add_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ hh)
  rw [abs_mul, abs_of_nonneg (show 0 ≤ x⁻¹-y⁻¹ from hdiff)]
  exact mul_le_mul_of_nonneg_right he hdiff

lemma reciprocalError_diff {N M : ℕ} (hN : 2 ≤ N) (hM : N ≤ M) {z C δ : ℝ}
    (he : ∀ n ≥ N, |weightedError n - z| ≤ C)
    (hd : (N : ℝ)⁻¹ ≤ δ) :
    |reciprocalError M - reciprocalError N| ≤ (2*C + δ) / log N := by
  have hn : 1 < (N : ℝ) := by exact_mod_cast hN
  have hδ : 0 ≤ δ := le_trans (by positivity) hd
  have h : |remainder z M - remainder z N| ≤
      (C + δ) * ((log (N:ℝ))⁻¹ - (log (M:ℝ))⁻¹) := by
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m h ih =>
      have hd' : (m : ℝ)⁻¹ ≤ δ := by
        apply le_trans _ hd
        simp only [← one_div]
        exact one_div_le_one_div_of_le (by linarith) (by exact_mod_cast h)
      have h' := remainder_step (hN.trans h) (he m h) hd'
      have h'' := abs_sub_le (remainder z (m+1)) (remainder z m) (remainder z N)
      linarith
  have ha : ∀ n ≥ N, |(weightedError n-z)/log n| ≤ C / log n := by
    intro n h
    have hn' : 0 < log (n:ℝ) := log_pos (hn.trans_le (by exact_mod_cast h))
    rw [abs_div, abs_of_pos hn']
    exact div_le_div_of_nonneg_right (he n h) hn'.le
  have ht : reciprocalError M - reciprocalError N =
      remainder z M - remainder z N + (weightedError M-z)/log M - (weightedError N-z)/log N := by
    unfold remainder
    ring
  rw [ht]
  refine (abs_sub _ _).trans (le_trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add h (ha M hM))) (ha N le_rfl)) ?_)
  simp only [div_eq_mul_inv]
  have hy := log_pos (show 1 < (M:ℝ) from hn.trans_le (by exact_mod_cast hM))
  have hp := mul_nonneg hδ (inv_pos.mpr hy).le
  linarith

/-- Uniform interval form of Mertens' reciprocal sum estimate. -/
theorem reciprocalError_uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 2 ≤ N → N ≤ M →
      |reciprocalError M - reciprocalError N| ≤ C / log N := by
  obtain ⟨C, hc, hb⟩ := weightedError_bounded
  refine ⟨2*C+1, by positivity, fun M N hn hm => ?_⟩
  apply reciprocalError_diff hn hm (z := 0)
  · intro n h
    simpa using hb n (by omega)
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ N by omega))

theorem reciprocalError_limit : ∃ c, Tendsto reciprocalError atTop (𝓝 c) := by
  obtain ⟨C, hc, hb⟩ := reciprocalError_uniform
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  have ht : Tendsto (fun n : ℕ => C / log n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hn, he⟩ := ((eventually_ge_atTop 2).and (ht.eventually (gt_mem_nhds hε))).exists
  refine ⟨N, fun n h => ?_⟩
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hb n N hn h) he

/-- A convergent weighted error would suffice for a uniform little-oh on every tail. -/
theorem reciprocalError_small_of_weighted {z : ℝ} (hz : Tendsto weightedError atTop (𝓝 z))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ M ≥ N, |reciprocalError M - reciprocalError N| ≤ ε / log N := by
  have h₁ : 0 < ε/3 := by positivity
  have ht : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_natCast_atTop_atTop.inv_tendsto_atTop
  obtain ⟨N,hn⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hz (ε/3) h₁)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 2,
    ht.eventually (gt_mem_nhds h₁)] with n h h₂ h₃
  intro m hm
  rw [show ε / log n = (2*(ε/3)+ε/3)/log n by ring]
  refine reciprocalError_diff h₂ hm (z := z) ?_ (le_of_lt h₃)
  intro k hk
  simpa [Real.dist_eq] using (hn k (h.trans hk)).le

private def productCorrection (p : ℕ) : ℝ :=
  if p.Prime then log ((1-(p:ℝ)⁻¹)⁻¹) - (p:ℝ)⁻¹ else 0

private lemma correction_le (p : ℕ) :
    0 ≤ productCorrection p ∧ productCorrection p ≤ 2 * (1 / (p:ℝ)^2) := by
  unfold productCorrection
  split
  next hp =>
    have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have ho : 1 < (p:ℝ) := by linarith
    have h₀ : 0 < (p:ℝ) := by linarith
    have hd := sub_pos.mpr (inv_lt_one_of_one_lt₀ ho)
    constructor
    · rw [log_inv]
      linarith [log_le_sub_one_of_pos hd]
    · have hb := log_le_sub_one_of_pos (inv_pos.mpr hd)
      refine (sub_le_sub_right hb _).trans ?_
      rw [show ((1-(p:ℝ)⁻¹)⁻¹ - 1) - (p:ℝ)⁻¹ =
          ((p:ℝ) / ((p:ℝ)-1)) * (1/(p:ℝ)^2) by
        field_simp
        ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      rw [div_le_iff₀ (by linarith : 0 < (p:ℝ)-1)]
      linarith
  next => exact ⟨le_rfl, by positivity⟩

private theorem correction_summable : Summable productCorrection :=
  Summable.of_nonneg_of_le (fun p => (correction_le p).1) (fun p => (correction_le p).2)
    ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2:ℕ))).mul_left 2)

private theorem log_mertens_eq (N : ℕ) :
    log (mertens N) - log (log N) =
      reciprocalError N + ∑ n ∈ range (N+1), productCorrection n := by
  have hp : ∀ p ∈ N.primesLE, (1 - (p:ℝ)⁻¹)⁻¹ ≠ 0 := by
    intro p h
    have h₁ : 1 < (p:ℝ) := by exact_mod_cast (Nat.mem_primesLE.mp h).2.one_lt
    exact (inv_pos.mpr (sub_pos.mpr (inv_lt_one_of_one_lt₀ h₁))).ne'
  have hs : ∑ n ∈ range (N+1), productCorrection n =
      ∑ p ∈ N.primesLE, (log ((1-(p:ℝ)⁻¹)⁻¹) - (p:ℝ)⁻¹) := by
    rw [Nat.primesLE, Nat.primesBelow, sum_filter]
    rfl
  rw [hs, sum_sub_distrib, reciprocalError, mertens, primeProduct]
  unfold Nat.primesLE at hp ⊢
  rw [Real.log_prod hp]
  ring

/-- The normalizing factor converges to a strictly positive constant.
Its value is unnecessary for the comparison of two sizes. -/
theorem mertens_limit :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => mertens n / log n) atTop (𝓝 c) := by
  obtain ⟨c,hc⟩ := reciprocalError_limit
  have ht := correction_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨exp (c + ∑' p, productCorrection p), exp_pos _, ?_⟩
  refine ((hc.add ht).rexp).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hl := log_pos (show 1 < (n:ℝ) by exact_mod_cast hn)
  change exp (reciprocalError n + ∑ i ∈ range (n+1), productCorrection i) = _
  rw [← log_mertens_eq, ← log_div (mertens_pos n).ne' hl.ne',
    exp_log (div_pos (mertens_pos n) hl)]

/-- Removing higher prime powers preserves convergence of the weighted error. -/
theorem weightedError_limit_of_mangoldt {l : ℝ}
    (hl : Tendsto (fun n : ℕ => (∑ d ∈ Ioc 0 n, Λ d / (d : ℝ)) - log n) atTop (𝓝 l)) :
    ∃ z, Tendsto weightedError atTop (𝓝 z) := by
  have ht := nonprime_summable.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  refine ⟨l - ∑' n, nonprime n, (hl.sub ht).congr' ?_⟩
  filter_upwards with N
  have h0 : nonprime 0 = 0 := by simp [nonprime]
  have hss : ∑ n ∈ range (N+1), nonprime n = ∑ n ∈ Ioc 0 N, nonprime n := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.Ioc_insert_left (Nat.zero_le N),
      sum_insert (by simp), h0, zero_add]
  change _ - (∑ n ∈ range (N+1), nonprime n) = _
  rw [hss, sub_right_comm, ← sum_sub_distrib, weightedError]
  have hfilter : N.primesLE = (Ioc 0 N).filter Nat.Prime := by
    ext d
    simp only [Nat.mem_primesLE, mem_filter, mem_Ioc]
    exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩
  rw [hfilter, sum_filter]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  by_cases hp : n.Prime
  · simp [hp, nonprime, vonMangoldt_apply_prime hp]
  · simp [hp, nonprime]

end
end Erdos490.Primes

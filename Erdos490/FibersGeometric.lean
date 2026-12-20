module

public import Erdos490.FibersDensity

/-!
# From geometric prime exponents to Poisson jumps

Adjoining a prime multiplies the large-prime part by a geometric power. For
a rate `q = 1/p` both the geometric and Poisson laws dominate masses
`1-q` at zero and `q*(1-q)` at one. The unmatched mass of either law is
exactly `q²`, so replacing one exponent in a nonnegative average bounded
by `L` costs at most `L*q²`.
-/

@[expose] public section

namespace Erdos490
open Finset Real
noncomputable section

variable {S : Finset ℕ} {p : ℕ} {L : ℝ}
    (K : ℕ) (R : ℚ → Bool) (i : Bool)

@[fun_prop]
theorem fiberProfile_measurable : Measurable (fiberProfile K R i) := by
  have hm : Measurable (fun n : ℕ => (fiberSize K R i n : ℝ)) := .of_discrete
  exact Measurable.mul (by fun_prop) (hm.comp Real.measurable_exp.nat_floor)

@[fun_prop]
theorem mixedProfile_measurable (S : Finset ℕ) : Measurable (mixedProfile S K R i) := by
  apply Measurable.tsum
  intro d
  fun_prop

@[fun_prop]
theorem mixedDensity_measurable (S : Finset ℕ) (L : ℝ) : Measurable (mixedDensity S K R i L) := by
  unfold mixedDensity
  fun_prop

theorem mixedProfile_insert (h : ∀ q ∈ S, Nat.Prime q)
    (hp : p.Prime) (hs : p ∉ S) (x : ℝ) :
    mixedProfile (insert p S) K R i x =
      ∑' a : ℕ, ((p : ℝ)⁻¹)^a * mixedProfile S K R i (x - a * log p) := by
  have h' : ∀ q ∈ insert p S, Nat.Prime q := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact h _ hq
  let e := Nat.equivProdNatFactoredNumbers hp hs
  have he := e.summable_iff.mpr (mixedProfile_summable K R i h' x)
  rw [mixedProfile, ← e.tsum_eq]
  refine he.tsum_prod.trans ?_
  apply tsum_congr
  intro a
  rw [mixedProfile, ← tsum_mul_left]
  apply tsum_congr
  intro d
  have hd : (d : ℕ) ≠ 0 := d.2.1
  simp only [Function.comp_apply, e, Nat.equivProdNatFactoredNumbers_apply',
    Nat.cast_mul, Nat.cast_pow]
  rw [log_mul (pow_ne_zero a (Nat.cast_ne_zero.mpr hp.ne_zero)) (Nat.cast_ne_zero.mpr hd),
    log_pow, mul_inv, ← inv_pow, ← sub_sub]
  ring

/-- Average over the geometric exponent of a single prime. -/
def geometricStep (p : ℕ) (L : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' a : ℕ, (1 - (p : ℝ)⁻¹) * ((p : ℝ)⁻¹)^a * f (t - a * (log p / L))

/-- Average over a Poisson number of jumps of size `log p / L`. -/
def poissonStep (p : ℕ) (L : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑' a : ℕ, (exp (-(p : ℝ)⁻¹) * ((p : ℝ)⁻¹)^a / a.factorial) * f (t - a * (log p / L))

theorem mixedDensity_insert (h : ∀ q ∈ S, Nat.Prime q)
    (hp : p.Prime) (hs : p ∉ S) (hL : 0 < L) (t : ℝ) :
    mixedDensity (insert p S) K R i L t = geometricStep p L (mixedDensity S K R i L) t := by
  unfold geometricStep mixedDensity
  rw [mixedProfile_insert K R i h hp hs, ← tsum_mul_left]
  apply tsum_congr
  intro a
  rw [show L * (t - (a : ℝ) * (log p / L)) = L*t - a * log p by field_simp]
  unfold primeProduct
  rw [prod_insert hs]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private theorem common_mass {q : ℝ} :
    HasSum (fun n : ℕ => (if n = 0 then 1-q else 0) + (if n = 1 then (1-q)*q else 0))
      (1 - q^2) := by
  rw [show 1 - q^2 = 1-q + (1-q)*q by ring]
  exact (hasSum_ite_eq 0 (1-q)).add (hasSum_ite_eq 1 ((1-q)*q))

private theorem remainder_bound {f g w : ℕ → ℝ} {q M : ℝ}
    (hw : HasSum w 1) (hg : HasSum g (1-q^2)) (hg₀ : ∀ n, 0 ≤ g n) (hgw : ∀ n, g n ≤ w n)
    (hf : ∀ n, 0 ≤ f n) (hfM : ∀ n, f n ≤ M) :
    0 ≤ (∑' n, w n * f n) - ∑' n, g n * f n ∧
    (∑' n, w n * f n) - ∑' n, g n * f n ≤ q^2 * M := by
  have hw₀ (n) := (hg₀ n).trans (hgw n)
  have h₁ : Summable (fun n => w n * f n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hw₀ n) (hf n))
      (fun n => mul_le_mul_of_nonneg_left (hfM n) (hw₀ n)) (hw.mul_right M).summable
  have h₂ : Summable (fun n => g n * f n) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (hg₀ n) (hf n))
      (fun n => mul_le_mul_of_nonneg_right (hgw n) (hf n)) h₁
  refine ⟨sub_nonneg.mpr (h₂.tsum_le_tsum
    (fun n => mul_le_mul_of_nonneg_right (hgw n) (hf n)) h₁), ?_⟩
  rw [← h₁.tsum_sub h₂]
  have hh := (hw.sub hg).mul_right M
  refine ((h₁.sub h₂).tsum_le_tsum ?_ hh.summable).trans_eq ?_
  · intro n
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_left (hfM n) (sub_nonneg.mpr (hgw n))
  · rw [hh.tsum_eq, sub_sub_cancel]

theorem geometric_poisson_bound (hp : p.Prime) {f : ℝ → ℝ} (hf : ∀ t, 0 ≤ f t)
    (hfL : ∀ t, f t ≤ L) (t : ℝ) :
    |geometricStep p L f t - poissonStep p L f t| ≤ ((p : ℝ)⁻¹)^2 * L := by
  let q := (p : ℝ)⁻¹
  have hq : 0 ≤ q := by unfold q; positivity
  have hq' : q < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  have hq₁ := (sub_pos.mpr hq').le
  let g := fun n : ℕ => (if n = 0 then 1-q else 0) + (if n = 1 then (1-q)*q else 0)
  let v := fun a : ℕ => f (t - a * (log p / L))
  have hv (a) : 0 ≤ v a := hf _
  have hvL (a) : v a ≤ L := hfL _
  have hg₀ (n) : 0 ≤ g n := by unfold g; split_ifs <;> positivity
  have hG : HasSum (fun n : ℕ => (1-q) * q^n) 1 := by
    simpa only [mul_inv_cancel₀ (sub_pos.mpr hq').ne'] using
      (hasSum_geometric_of_lt_one hq hq').mul_left (1-q)
  have hP : HasSum (fun n : ℕ => exp (-q) * q^n / n.factorial) 1 :=
    ProbabilityTheory.hasSum_one_poissonMeasure ⟨q, hq⟩
  have he := one_sub_le_exp_neg q
  have h₁ := remainder_bound hG common_mass hg₀ (by
    intro n
    rcases n with _ | _ | n
    · simp
    · simp
    · simp; positivity) hv hvL
  have h₂ := remainder_bound hP common_mass hg₀ (by
    intro n
    rcases n with _ | _ | n
    · simpa [g] using he
    · simpa [g] using mul_le_mul_of_nonneg_right he hq
    · simp; positivity) hv hvL
  change |(∑' n : ℕ, (1-q) * q^n * v n) - (∑' n : ℕ, exp (-q) * q^n / n.factorial * v n)| ≤ q^2 * L
  rw [abs_le]
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

end
end Erdos490

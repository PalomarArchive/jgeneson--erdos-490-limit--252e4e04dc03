module

public import Erdos490.FourierPoisson

/-!
# Poisson jumps at a prime

A single atom of intensity `1/p` yields a Poisson number of identical jumps.
This computes the integral at every point, including discontinuities of the
function being averaged.
-/

@[expose] public section

namespace Erdos490
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section

/-- The intensity contributed by a prime. -/
def primeAtom (p : ℕ) (L : ℝ) : Measure ℝ :=
  ENNReal.ofReal (p : ℝ)⁻¹ • Measure.dirac (log p / L)

instance primeAtom_finite (p : ℕ) (L : ℝ) : IsFiniteMeasure (primeAtom p L) := by
  constructor
  simp [primeAtom]

/-- The discrete intensity of a finite collection of primes. -/
def primeIntensity (S : Finset ℕ) (L : ℝ) : Measure ℝ := ∑ p ∈ S, primeAtom p L

instance primeIntensity_finite (S : Finset ℕ) (L : ℝ) :
    IsFiniteMeasure (primeIntensity S L) := by
  induction S using Finset.induction_on with
  | empty => simp [primeIntensity]; infer_instance
  | @insert a s ha ih =>
    rw [primeIntensity, Finset.sum_insert ha]
    change IsFiniteMeasure (primeAtom a L + primeIntensity s L)
    infer_instance

theorem primeIntensity_insert {S : Finset ℕ} {p : ℕ} (hp : p ∉ S) (L : ℝ) :
    primeIntensity (insert p S) L = primeIntensity S L + primeAtom p L := by
  rw [primeIntensity, Finset.sum_insert hp, add_comm, primeIntensity]

theorem jumpPower_atom (q x : ℝ) (a : ℕ) :
    jumpPower (ENNReal.ofReal q • Measure.dirac x) a =
      ENNReal.ofReal q ^ a • Measure.dirac (a * x) := by
  induction a with
  | zero => simp [jumpPower]
  | succ a ih =>
    rw [jumpPower, ih, Measure.conv_smul_left, Measure.conv_smul_right, Measure.dirac_conv_dirac,
      smul_smul, pow_succ', Nat.cast_succ, add_mul, one_mul, add_comm x]

theorem jumpLaw_atom (q x : ℝ) (hq : 0 ≤ q) :
    jumpLaw (ENNReal.ofReal q • Measure.dirac x) =
      Measure.sum (fun a : ℕ =>
        ENNReal.ofReal (exp (-q) * q^a / a.factorial) • Measure.dirac (a * x)) := by
  have hm : (ENNReal.ofReal q • Measure.dirac x).real univ = q := by
    simp [measureReal_def, ENNReal.toReal_ofReal hq]
  rw [jumpLaw, hm]
  congr 1
  funext a
  rw [jumpPower_atom, smul_smul, ← ENNReal.ofReal_pow hq,
    ← ENNReal.ofReal_mul (by positivity), div_mul_eq_mul_div]

theorem jumpLaw_atom_integral (f : ℝ → ℝ) (q x : ℝ) (hq : 0 ≤ q) :
    ∫ y, f y ∂jumpLaw (ENNReal.ofReal q • Measure.dirac x) =
      ∑' a : ℕ, (exp (-q) * q^a / a.factorial) * f (a * x) := by
  rw [jumpLaw_atom q x hq, integral_sum_dirac (fun _ => ENNReal.ofReal_ne_top)]
  apply tsum_congr
  intro a
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

@[simp] theorem jumpLaw_zero : jumpLaw 0 = Measure.dirac 0 := by
  apply Measure.ext_of_charFun
  funext w
  simp [jumpLaw_charFun]

/-- Integrate a bounded measurable function against the law of the sum of
two independent jump collections. -/
theorem jumpLaw_integral_add (ν τ : Measure ℝ) [IsFiniteMeasure ν] [IsFiniteMeasure τ]
    {f : ℝ → ℝ} {C : ℝ} (hf : Measurable f) (hb : ∀ x, ‖f x‖ ≤ C) :
    ∫ x, f x ∂jumpLaw (ν + τ) = ∫ x, ∫ y, f (x+y) ∂jumpLaw τ ∂jumpLaw ν := by
  rw [jumpLaw_add, Measure.conv, integral_map (by fun_prop) hf.aestronglyMeasurable]
  apply integral_prod
  exact (integrable_const C).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => hb _)

end
end Erdos490

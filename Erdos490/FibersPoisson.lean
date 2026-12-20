module

public import Erdos490.FibersGeometric
public import Erdos490.FibersJump

/-!
# Replacing a finite set of geometric exponents by Poisson jumps

The primes in `S` retain their exact geometric laws. Those in `T` are
replaced one by one. The estimate holds for all points, with no regularity
required of the ratio coloring.
-/

@[expose] public section

namespace Erdos490
open Finset Real MeasureTheory
noncomputable section

variable {S T : Finset ℕ} {p : ℕ} {L : ℝ}
    (K : ℕ) (R : ℚ → Bool) (i : Bool)

theorem integral_primeAtom (f : ℝ → ℝ) (p : ℕ) (L t : ℝ) :
    ∫ y, f (t-y) ∂jumpLaw (primeAtom p L) = poissonStep p L f t :=
  jumpLaw_atom_integral (fun y => f (t-y)) (p : ℝ)⁻¹ (log p / L) (by positivity)

@[fun_prop]
theorem poissonStep_measurable {f : ℝ → ℝ} (hf : Measurable f) (p : ℕ) (L : ℝ) :
    Measurable (poissonStep p L f) := by
  apply Measurable.tsum
  intro a
  fun_prop

theorem poissonStep_norm_le {f : ℝ → ℝ} (hf : ∀ t, ‖f t‖ ≤ L) (p : ℕ) (t : ℝ) :
    ‖poissonStep p L f t‖ ≤ L := by
  rw [← integral_primeAtom]
  have h : ∀ᵐ y ∂jumpLaw (primeAtom p L), ‖f (t-y)‖ ≤ L :=
    Filter.Eventually.of_forall fun y => hf _
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const h

theorem mixedDensity_norm_le (h : ∀ q ∈ S, Nat.Prime q) (hL : 0 < L) (t : ℝ) :
    ‖mixedDensity S K R i L t‖ ≤ L := by
  rw [Real.norm_of_nonneg (mixedDensity_nonneg K R i h hL _)]
  exact mixedDensity_le K R i h hL t

private theorem integrable_shift {f : ℝ → ℝ} (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hf : Measurable f) (hb : ∀ t, ‖f t‖ ≤ L) (t : ℝ) :
    Integrable (fun x => f (t-x)) μ :=
  (integrable_const L).mono' (hf.comp (by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => hb _)

private theorem one_prime_cost (h : ∀ q ∈ S, Nat.Prime q) (hp : p.Prime) (hs : p ∉ S)
    (ν : Measure ℝ) [IsFiniteMeasure ν] (hL : 0 < L) (t : ℝ) :
    |(∫ x, mixedDensity (insert p S) K R i L (t-x) ∂jumpLaw ν) -
      (∫ x, mixedDensity S K R i L (t-x) ∂jumpLaw (ν + primeAtom p L))| ≤
        ((p : ℝ)⁻¹)^2 * L := by
  have h' : ∀ q ∈ insert p S, Nat.Prime q := by
    intro q hq
    rcases mem_insert.mp hq with rfl | hq
    · exact hp
    · exact h _ hq
  let f := mixedDensity S K R i L
  let g := mixedDensity (insert p S) K R i L
  have hf : Measurable f := mixedDensity_measurable K R i S L
  have hfn (x) : ‖f x‖ ≤ L := mixedDensity_norm_le K R i h hL x
  have hg : Measurable g := mixedDensity_measurable K R i _ _
  have hgn (x) : ‖g x‖ ≤ L := mixedDensity_norm_le K R i h' hL x
  have he :
      (∫ x, f (t-x) ∂jumpLaw (ν + primeAtom p L)) =
        ∫ x, poissonStep p L f (t-x) ∂jumpLaw ν := by
    rw [jumpLaw_integral_add ν (primeAtom p L)
      (show Measurable (fun x => f (t-x)) from hf.comp (by fun_prop)) (fun x => hfn _)]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    dsimp only
    rw [← integral_primeAtom]
    simp_rw [sub_sub]
  change |(∫ x, g (t-x) ∂jumpLaw ν) - (∫ x, f (t-x) ∂jumpLaw (ν + primeAtom p L))| ≤ _
  rw [he, ← integral_sub (integrable_shift _ hg hgn _)
    (integrable_shift _ (poissonStep_measurable hf _ _) (poissonStep_norm_le hfn p) _),
    ← Real.norm_eq_abs]
  have hb : ∀ᵐ x ∂jumpLaw ν, ‖g (t-x) - poissonStep p L f (t-x)‖ ≤ ((p : ℝ)⁻¹)^2 * L := by
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs]
    unfold g
    rw [mixedDensity_insert K R i h hp hs hL]
    exact geometric_poisson_bound hp (mixedDensity_nonneg K R i h hL)
      (mixedDensity_le K R i h hL) _
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

/-- Pointwise cost of replacing the geometric exponents on `T` by the law
of Poisson jumps with intensity `∑ (1/p) δ_{log p / L}`. -/
theorem mixedDensity_poisson (h : ∀ q ∈ S, Nat.Prime q) (h' : ∀ q ∈ T, Nat.Prime q)
    (hd : Disjoint S T) (hL : 0 < L) (t : ℝ) :
    |mixedDensity (S ∪ T) K R i L t -
      (∫ x, mixedDensity S K R i L (t-x) ∂jumpLaw (primeIntensity T L))| ≤
        ∑ p ∈ T, ((p : ℝ)⁻¹)^2 * L := by
  induction T using Finset.induction_on generalizing S with
  | empty => simp [primeIntensity]
  | @insert p T hpT ih =>
    have hp := h' p (mem_insert_self p T)
    have hpS : p ∉ S := fun hps => disjoint_left.mp hd hps (mem_insert_self p T)
    have hs' : ∀ q ∈ insert p S, Nat.Prime q := by
      intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact hp
      · exact h _ hq
    have hd' : Disjoint (insert p S) T := by
      apply disjoint_left.mpr
      intro q hq hqt
      rcases mem_insert.mp hq with rfl | hq
      · exact hpT hqt
      · exact disjoint_left.mp hd hq (mem_insert_of_mem hqt)
    have h₁ := ih hs' (fun q hq => h' q (mem_insert_of_mem hq)) hd'
    have h₂ := one_prime_cost K R i h hp hpS (primeIntensity T L) hL t
    rw [show S ∪ insert p T = insert p S ∪ T by ext; simp, primeIntensity_insert hpT,
      sum_insert hpT, add_comm (((p : ℝ)⁻¹)^2 * L)]
    exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end
end Erdos490

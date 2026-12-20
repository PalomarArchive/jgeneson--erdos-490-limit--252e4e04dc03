module

public import Erdos490.CDFCount

/-!
# Pointwise decay of the small-prime density

The estimate is uniform for every cutoff r ≥ 4 that includes the smooth
primes. The loss 1/t is bounded on each interval bounded away from zero.
-/

@[expose] public section

namespace Erdos490
open Finset Real
noncomputable section

variable (K : ℕ) (R : ℚ → Bool) (i : Bool) {S : Finset ℕ} {r L t : ℝ}

private lemma disjoint_smooth (hbig : ∀ p ∈ S, K < p) {d m : ℕ}
    (hd : d ∈ Nat.factoredNumbers S) (hm : m ∈ Nat.smoothNumbers (K + 1)) :
    Nat.Coprime d m := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpm
  have := hbig p (Nat.mem_factoredNumbers'.mp hd p hp hpd)
  have := Nat.mem_smoothNumbers'.mp hm p hp hpm
  omega

private def smoothParts (K : ℕ) (x : ℝ) (d : ℕ) : Finset ℕ :=
  Nat.smoothNumbersUpTo ⌊exp (x - log d)⌋₊ (K + 1)

private lemma smoothParts_count (hbig : ∀ p ∈ S, K < p) (x : ℝ) :
    (∑ d ∈ factoredUpTo S x, (smoothParts K x d).card) ≤
      (factoredUpTo (S ∪ (K + 1).primesBelow) x).card := by
  let U := (factoredUpTo S x).sigma (smoothParts K x)
  let f : (Σ _ : ℕ, ℕ) → ℕ := fun z ↦ z.1 * z.2
  have hm : Set.MapsTo f ↑U ↑(factoredUpTo (S ∪ (K + 1).primesBelow) x) := by
    rintro ⟨d,m⟩ h
    obtain ⟨hd, hm⟩ := mem_sigma.mp h
    obtain ⟨hd, _⟩ := mem_factoredUpTo.mp hd
    obtain ⟨hmx, hms⟩ := Nat.mem_smoothNumbersUpTo.mp hm
    have hd' := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hd.1)
    refine mem_factoredUpTo.mpr ⟨Nat.mul_mem_factoredNumbers
      (Nat.factoredNumbers_mono subset_union_left hd) ?_, ?_⟩
    · exact Nat.mem_factoredNumbers'.mpr fun p hp hpm ↦ mem_union_right _
        (Nat.mem_primesBelow.mpr ⟨Nat.mem_smoothNumbers'.mp hms p hp hpm, hp⟩)
    · have h := (Nat.le_floor_iff (exp_pos _).le).mp hmx
      rw [exp_sub, exp_log hd', le_div_iff₀ hd', mul_comm] at h
      exact (Nat.cast_mul d m).trans_le h
  have hi : Set.InjOn f ↑U := by
    rintro ⟨d,m⟩ hdm ⟨e,n⟩ hen (he : d * m = e * n)
    obtain ⟨hd, hm⟩ := mem_sigma.mp hdm
    obtain ⟨he', hn⟩ := mem_sigma.mp hen
    have hd' := (mem_factoredUpTo.mp hd).1
    have he'' := (mem_factoredUpTo.mp he').1
    have hdn := disjoint_smooth K hbig hd' (Nat.mem_smoothNumbersUpTo.mp hn).2
    have hem := disjoint_smooth K hbig he'' (Nat.mem_smoothNumbersUpTo.mp hm).2
    have hde : d = e := Nat.dvd_antisymm
      (hdn.dvd_of_dvd_mul_right (he ▸ dvd_mul_right d m))
      (hem.dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right e n))
    subst e
    rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd'.1) he]
  simpa only [U, card_sigma] using card_le_card_of_injOn f hm hi

private lemma mixedProfile_count (hbig : ∀ p ∈ S, K < p) (x : ℝ) :
    mixedProfile S K R i x ≤ exp (-x) * (factoredUpTo (S ∪ (K + 1).primesBelow) x).card := by
  let f := fun d : ℕ ↦ (d : ℝ)⁻¹ * fiberProfile K R i (x - log d)
  change (∑' d : Nat.factoredNumbers S, f d) ≤ _
  rw [_root_.tsum_subtype _ f, tsum_eq_sum (s := factoredUpTo S x)]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (smoothParts_count K hbig x)) (exp_pos _).le)
    rw [Nat.cast_sum, mul_sum]
    refine sum_le_sum fun d hd ↦ ?_
    have hd' := (mem_factoredUpTo.mp hd).1
    have hd₀ := Nat.cast_pos (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hd'.1)
    rw [Set.indicator_of_mem hd']
    unfold f
    rw [fiberProfile, neg_sub, exp_sub, exp_log hd₀, exp_neg, ← mul_assoc, ← mul_div_assoc,
      inv_mul_cancel₀ hd₀.ne', one_div]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (fiberSize_le K R i _)) (by positivity)
  · intro d hd
    by_cases hm : d ∈ Nat.factoredNumbers S
    · have h : exp x < d := lt_of_not_ge (fun h ↦ hd (mem_factoredUpTo.mpr ⟨hm,h⟩))
      have hl := (lt_log_iff_exp_lt (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm.1))).mpr h
      rw [Set.indicator_of_mem hm]
      exact mul_eq_zero_of_right _ (fiberProfile_zero_of_neg K R i (sub_neg.mpr hl))
    · exact Set.indicator_of_notMem hm f

/-- All dependence on the coloring of smooth ratios has been removed. -/
def tailConstant (K : ℕ) : ℝ := (7 * exp 2 + 17) * mertens K * exp 24

theorem tailConstant_pos (K : ℕ) : 0 < tailConstant K := by
  have := mertens_pos K
  unfold tailConstant
  positivity

private lemma mixedProfile_decay (hS : ∀ p ∈ S, Nat.Prime p) (hbig : ∀ p ∈ S, K < p)
    (hr : 4 ≤ r) (hb : ∀ p ∈ S, log p ≤ r) (hK : log K ≤ r) {x : ℝ} (hx : 0 < x) :
    mixedProfile S K R i x * x ≤ tailConstant K * exp (-x / r) * primeProduct S := by
  have hU : ∀ p ∈ S ∪ (K + 1).primesBelow, Nat.Prime p := by
    intro p hp
    exact (mem_union.mp hp).elim (hS p) Nat.prime_of_mem_primesBelow
  have hU' : ∀ p ∈ S ∪ (K + 1).primesBelow, log p ≤ r := by
    intro p hp
    rcases mem_union.mp hp with h | h
    · exact hb p h
    have h' := Nat.mem_primesBelow.mp h
    exact (log_le_log (Nat.cast_pos.mpr h'.2.pos)
      (Nat.cast_le.mpr (Nat.lt_succ_iff.mp h'.1))).trans hK
  have hd : Disjoint S (K + 1).primesBelow := by
    refine disjoint_left.mpr fun p hp h ↦ ?_
    exact (hbig p hp).not_ge (Nat.lt_succ_iff.mp (Nat.mem_primesBelow.mp h).1)
  have he : primeProduct (S ∪ (K + 1).primesBelow) = primeProduct S * mertens K :=
    prod_union hd
  refine (mul_le_mul_of_nonneg_right (mixedProfile_count K R i hbig x) hx.le).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left (factoredUpTo_count hU hr hU' x) (exp_pos _).le).trans_eq ?_
  rw [he, tailConstant, show x - x / r = x + -x / r by ring, exp_add, exp_neg]
  field_simp

/-- Pointwise decay with an arbitrary prime cutoff r. -/
theorem mixedDensity_tail_strong (hS : ∀ p ∈ S, Nat.Prime p) (hbig : ∀ p ∈ S, K < p)
    (hr : 4 ≤ r) (hb : ∀ p ∈ S, log p ≤ r) (hK : log K ≤ r)
    (hL : 0 < L) (ht : 0 < t) :
    mixedDensity S K R i L t ≤ tailConstant K / t * exp (-(L*t)/r) := by
  have hp := primeProduct_pos hS
  have hm := fiberMass_pos K R i
  have hc := tailConstant_pos K
  have h := mixedProfile_decay K R i hS hbig hr hb hK (mul_pos hL ht)
  rw [mixedDensity]
  field_simp
  have h' := mul_le_mul_of_nonneg_right (one_le_fiberMass K R i)
    (show 0 ≤ tailConstant K * exp (-(L*t)/r) * primeProduct S by positivity)
  rw [neg_div] at h h'
  linarith only [h, h']

end
end Erdos490

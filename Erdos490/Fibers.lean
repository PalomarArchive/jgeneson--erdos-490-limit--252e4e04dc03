module

public import Erdos490.Basic

/-!
# Counting by ratios and prime factors

The prime color and the ratio color are separate parameters. A ratio color can
therefore stay fixed when the size and the prime coloring change. We use the
ordered ratios of all pairs of distinct elements, so the rule checks a ratio
and its reciprocal. The coloring extracted from an admissible pair is
invariant under inversion.
-/

@[expose] public section

namespace Erdos490
open Finset

/-- The primes in `(K,N]` of color `i`. -/
def colorPrimes (K N : ℕ) (P : ℕ → Bool) (i : Bool) : Finset ℕ :=
  (N+1).primesBelow.filter fun p => K < p ∧ P p = i

theorem mem_colorPrimes {K N p : ℕ} {P : ℕ → Bool} {i : Bool} :
    p ∈ colorPrimes K N P i ↔ p ≤ N ∧ p.Prime ∧ K < p ∧ P p = i := by
  simp [colorPrimes, Nat.mem_primesBelow, and_assoc]

/-- The allowed large-prime parts `d` up to `N`, including 1 when `N ≥ 1`. -/
def colorParts (K N : ℕ) (P : ℕ → Bool) (i : Bool) : Finset ℕ :=
  (range (N+1)).filter fun d => d ∈ Nat.factoredNumbers (colorPrimes K N P i)

theorem mem_colorParts {K N d : ℕ} {P : ℕ → Bool} {i : Bool} :
    d ∈ colorParts K N P i ↔ d ≤ N ∧ d ∈ Nat.factoredNumbers (colorPrimes K N P i) := by
  simp [colorParts]

/-- All ordered ratios of distinct members have the prescribed color. -/
def Ratios (R : ℚ → Bool) (i : Bool) (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y → R ((x : ℚ) / y) = i

/-- A feasible collection of smooth parts for one fiber. The smoothness
parameter in Mathlib is an exclusive upper bound on prime divisors. -/
def GoodFiber (K : ℕ) (R : ℚ → Bool) (i : Bool) (x : ℕ) (s : Finset ℕ) : Prop :=
  s ⊆ Nat.smoothNumbersUpTo x (K+1) ∧ Ratios R i s

/-- The maximum number of smooth parts in one fiber. -/
noncomputable def fiberSize (K : ℕ) (R : ℚ → Bool) (i : Bool) (x : ℕ) : ℕ := by
  classical
  exact ((Nat.smoothNumbersUpTo x (K+1)).powerset.filter (Ratios R i)).sup card

/-- The sum of the optimal sizes over all allowed large-prime parts. -/
noncomputable def colorSize (K N : ℕ) (P : ℕ → Bool) (R : ℚ → Bool) (i : Bool) : ℕ :=
  ∑ d ∈ colorParts K N P i, fiberSize K R i (N / d)

variable {K N d e x y : ℕ} {P : ℕ → Bool} {R : ℚ → Bool} {i : Bool}
    {A B : Finset ℕ}

theorem GoodFiber.card_le (h : GoodFiber K R i x A) : A.card ≤ fiberSize K R i x := by
  classical
  apply le_sup (f := card)
  exact mem_filter.mpr ⟨mem_powerset.mpr h.1, h.2⟩

theorem fiberSize_attained (K : ℕ) (R : ℚ → Bool) (i : Bool) (x : ℕ) :
    ∃ s, GoodFiber K R i x s ∧ s.card = fiberSize K R i x := by
  classical
  have h : (((Nat.smoothNumbersUpTo x (K+1)).powerset.filter (Ratios R i))).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [Ratios]⟩⟩
  obtain ⟨s, hs, he⟩ := exists_mem_eq_sup _ h card
  obtain ⟨hs, hr⟩ := mem_filter.mp hs
  exact ⟨s, ⟨mem_powerset.mp hs, hr⟩, he.symm⟩

theorem fiberSize_le (K : ℕ) (R : ℚ → Bool) (i : Bool) (x : ℕ) :
    fiberSize K R i x ≤ (Nat.smoothNumbersUpTo x (K+1)).card := by
  obtain ⟨s, hs, he⟩ := fiberSize_attained K R i x
  rw [← he]
  exact card_le_card hs.1

theorem fiberSize_zero (K : ℕ) (R : ℚ → Bool) (i : Bool) : fiberSize K R i 0 = 0 := by
  have h : Nat.smoothNumbersUpTo 0 (K+1) = ∅ := by
    ext n
    simp [Nat.mem_smoothNumbersUpTo, Nat.mem_smoothNumbers]
    grind
  exact Nat.eq_zero_of_le_zero (by simpa [h] using fiberSize_le K R i 0)

theorem fiberSize_pos (K : ℕ) (R : ℚ → Bool) (i : Bool) (hx : 0 < x) :
    0 < fiberSize K R i x := by
  have h : GoodFiber K R i x {1} := by
    refine ⟨singleton_subset_iff.mpr (Nat.mem_smoothNumbersUpTo.mpr ⟨hx, ?_⟩), ?_⟩
    · simp [Nat.mem_smoothNumbers]
    · simp [Ratios]
  change 1 ≤ _
  simpa only [card_singleton] using h.card_le

theorem fiberSize_mono (K : ℕ) (R : ℚ → Bool) (i : Bool) : Monotone (fiberSize K R i) := by
  intro x y hxy
  obtain ⟨s, hs, he⟩ := fiberSize_attained K R i x
  rw [← he]
  apply GoodFiber.card_le
  refine ⟨fun m hm => ?_, hs.2⟩
  obtain ⟨hmx, hms⟩ := Nat.mem_smoothNumbersUpTo.mp (hs.1 hm)
  exact Nat.mem_smoothNumbersUpTo.mpr ⟨hmx.trans hxy, hms⟩

/-! ## Factoring an integer into a large-prime part and a smooth part -/

private theorem split_number (K n : ℕ) (hn : 0 < n) :
    ∃ d m : ℕ, d * m = n ∧ m ∈ Nat.smoothNumbers (K+1) ∧
      ∀ p : ℕ, p.Prime → p ∣ d → K < p := by
  induction n using induction_on_primes with
  | zero => omega
  | one =>
    refine ⟨1, 1, rfl, by simp [Nat.mem_smoothNumbers], fun p hp hd => ?_⟩
    exact (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim
  | prime_mul p n hp ih =>
    obtain ⟨d, m, hdm, hm, hd⟩ := ih (Nat.pos_of_mul_pos_left hn)
    by_cases h : K < p
    · refine ⟨p*d, m, by rw [mul_assoc, hdm], hm, fun q hq hqpd => ?_⟩
      rcases hq.dvd_mul.mp hqpd with hqp | hqd
      · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp hqp ▸ h
      · exact hd _ hq hqd
    · refine ⟨d, p*m, by rw [mul_left_comm, hdm], ?_, hd⟩
      exact Nat.mul_mem_smoothNumbers (Nat.mem_smoothNumbers_of_lt hp.pos (by omega)) hm

private theorem colorPart_pos (hd : d ∈ colorParts K N P i) : 0 < d :=
  Nat.pos_of_ne_zero (mem_colorParts.mp hd).2.1

private theorem colorPart_prime (hd : d ∈ colorParts K N P i)
    {p : ℕ} (hp : p.Prime) (hdp : p ∣ d) : K < p ∧ P p = i :=
  (mem_colorPrimes.mp (Nat.mem_factoredNumbers'.mp (mem_colorParts.mp hd).2 p hp hdp)).2.2

private theorem coprime_smooth (hd : d ∈ colorParts K N P i)
    (hm : x ∈ Nat.smoothNumbers (K+1)) : d.Coprime x := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpx
  have := (colorPart_prime hd hp hpd).1
  have := Nat.mem_smoothNumbers'.mp hm p hp hpx
  omega

private theorem coprime_other {j : Bool} (hij : i ≠ j) (hd : d ∈ colorParts K N P i)
    (he : e ∈ colorParts K N P j) : d.Coprime e := by
  apply Nat.coprime_of_dvd
  intro p hp hpd hpe
  exact hij ((colorPart_prime hd hp hpd).2.symm.trans (colorPart_prime he hp hpe).2)

private theorem equal_parts (h : d * x = e * y)
    (hdy : d.Coprime y) (hex : e.Coprime x) : d = e := by
  apply Nat.dvd_antisymm
  · apply hdy.dvd_of_dvd_mul_right
    exact h ▸ dvd_mul_right d x
  · apply hex.dvd_of_dvd_mul_right
    exact h.symm ▸ dvd_mul_right e y

/-! ## Assembling the fibers -/

/-- Multiply each collection of smooth parts by its own large-prime part. -/
def assemble (K N : ℕ) (P : ℕ → Bool) (i : Bool) (M : ℕ → Finset ℕ) : Finset ℕ :=
  (colorParts K N P i).biUnion fun d => (M d).image (d * ·)

theorem mem_assemble {M : ℕ → Finset ℕ} {n : ℕ} :
    n ∈ assemble K N P i M ↔ ∃ d ∈ colorParts K N P i, ∃ m ∈ M d, d * m = n := by
  simp [assemble]

/-- A set respects the coloring if it is assembled from feasible fibers. -/
def Fits (K N : ℕ) (P : ℕ → Bool) (R : ℚ → Bool) (i : Bool) (A : Finset ℕ) : Prop :=
  ∃ M : ℕ → Finset ℕ, (∀ d ∈ colorParts K N P i, GoodFiber K R i (N / d) (M d)) ∧
    A = assemble K N P i M

private theorem GoodFiber.smooth (hs : GoodFiber K R i x A) (hy : y ∈ A) :
    y ∈ Nat.smoothNumbers (K+1) :=
  (Nat.mem_smoothNumbersUpTo.mp (hs.1 hy)).2

theorem Fits.subset (h : Fits K N P R i A) : A ⊆ Icc 1 N := by
  obtain ⟨M, hM, rfl⟩ := h
  intro n hn
  obtain ⟨d, hd, m, hm, rfl⟩ := mem_assemble.mp hn
  obtain ⟨hmn, hms⟩ := Nat.mem_smoothNumbersUpTo.mp ((hM d hd).1 hm)
  refine mem_Icc.mpr ⟨Nat.mul_pos (colorPart_pos hd) (Nat.pos_of_ne_zero hms.1), ?_⟩
  rw [mul_comm]
  exact (Nat.le_div_iff_mul_le (colorPart_pos hd)).mp hmn

theorem Fits.prime (h : Fits K N P R i A)
    {p a : ℕ} (hp : p.Prime) (hkp : K < p) (ha : a ∈ A) (hpa : p ∣ a) : P p = i := by
  obtain ⟨M, hM, rfl⟩ := h
  obtain ⟨d, hd, m, hm, rfl⟩ := mem_assemble.mp ha
  rcases hp.dvd_mul.mp hpa with hpd | hpm
  · exact (colorPart_prime hd hp hpd).2
  · have := Nat.mem_smoothNumbers'.mp ((hM d hd).smooth hm) p hp hpm
    omega

theorem Fits.separated (hA : Fits K N P R true A) (hB : Fits K N P R false B) :
    Separated K A B := by
  intro p hp hkp a ha b hb hpa hpb
  exact (by decide : true ≠ false) ((hA.prime hp hkp ha hpa).symm.trans (hB.prime hp hkp hb hpb))

theorem card_assemble {M : ℕ → Finset ℕ}
    (hM : ∀ d ∈ colorParts K N P i, GoodFiber K R i (N / d) (M d)) :
    (assemble K N P i M).card = ∑ d ∈ colorParts K N P i, (M d).card := by
  unfold assemble
  rw [card_biUnion]
  · refine sum_congr rfl fun d hd => card_image_iff.mpr ?_
    exact fun _ _ _ _ h => Nat.mul_left_cancel (colorPart_pos hd) h
  · intro d hd e he hne
    apply disjoint_left.mpr
    intro n hn hn'
    obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
    obtain ⟨m', hm', h⟩ := mem_image.mp hn'
    exact hne (equal_parts h.symm (coprime_smooth hd ((hM e he).smooth hm'))
      (coprime_smooth he ((hM d hd).smooth hm)))

theorem Fits.card_le (hA : Fits K N P R i A) : A.card ≤ colorSize K N P R i := by
  obtain ⟨M, hM, rfl⟩ := hA
  rw [card_assemble hM]
  exact sum_le_sum fun d hd => (hM d hd).card_le

theorem exists_optimal (K N : ℕ) (P : ℕ → Bool) (R : ℚ → Bool) (i : Bool) :
    ∃ A, Fits K N P R i A ∧ A.card = colorSize K N P R i := by
  choose M hM hcard using fun d : ℕ => fiberSize_attained K R i (N / d)
  have hm : ∀ d ∈ colorParts K N P i, GoodFiber K R i (N / d) (M d) := fun d _ => hM d
  refine ⟨assemble K N P i M, ⟨M, hm, rfl⟩, ?_⟩
  rw [card_assemble hm]
  exact sum_congr rfl fun d _ => hcard d


private theorem ratio_eq_iff {a b c d : ℕ} (hb : b ≠ 0) (hd : d ≠ 0) :
    (a : ℚ) / b = (c : ℚ) / d ↔ a*d = c*b := by
  rw [div_eq_div_iff (by exact_mod_cast hb : (b : ℚ) ≠ 0) (by exact_mod_cast hd : (d : ℚ) ≠ 0)]
  norm_cast

private theorem parts_of_collision {d' e' x' y' : ℕ} {j : Bool}
    (hij : i ≠ j) (hd : d ∈ colorParts K N P i) (hd' : d' ∈ colorParts K N P i)
    (he : e ∈ colorParts K N P j) (he' : e' ∈ colorParts K N P j)
    (hx : x ∈ Nat.smoothNumbers (K+1)) (hx' : x' ∈ Nat.smoothNumbers (K+1))
    (hy : y ∈ Nat.smoothNumbers (K+1)) (hy' : y' ∈ Nat.smoothNumbers (K+1))
    (h : (d*x)*(e*y) = (d'*x')*(e'*y')) : d = d' := by
  rw [mul_assoc, mul_assoc d'] at h
  exact equal_parts h
    ((coprime_smooth hd hx').mul_right
      ((coprime_other hij hd he').mul_right (coprime_smooth hd hy')))
    ((coprime_smooth hd' hx).mul_right
      ((coprime_other hij hd' he).mul_right (coprime_smooth hd' hy)))

/-- A product collision forces equal large-prime parts on each side, then
equal smooth parts by the incompatible ratio colors. -/
theorem Fits.admissible (hA : Fits K N P R true A) (hB : Fits K N P R false B) :
    Admissible A B := by
  obtain ⟨M, hM, rfl⟩ := hA
  obtain ⟨T, hT, rfl⟩ := hB
  intro a ha b hb a' ha' b' hb' h
  obtain ⟨d, hd, x, hx, rfl⟩ := mem_assemble.mp ha
  obtain ⟨e, he, y, hy, rfl⟩ := mem_assemble.mp hb
  obtain ⟨d', hd', x', hx', rfl⟩ := mem_assemble.mp ha'
  obtain ⟨e', he', y', hy', rfl⟩ := mem_assemble.mp hb'
  have hx₀ := (hM d hd).smooth hx
  have hx'₀ := (hM d' hd').smooth hx'
  have hy₀ := (hT e he).smooth hy
  have hy'₀ := (hT e' he').smooth hy'
  have hdd := parts_of_collision (by decide) hd hd' he he' hx₀ hx'₀ hy₀ hy'₀ h
  have hee := parts_of_collision (by decide) he he' hd hd' hy₀ hy'₀ hx₀ hx'₀
    (by rw [mul_comm (e*y), h, mul_comm])
  subst d' e'
  rw [mul_mul_mul_comm d x, mul_mul_mul_comm d x'] at h
  have hm := Nat.mul_left_cancel (Nat.mul_pos (colorPart_pos hd) (colorPart_pos he)) h
  have hxx : x = x' := by
    by_contra hxx
    have hyy : y' ≠ y := by
      intro hyy
      rw [hyy] at hm
      exact hxx (Nat.mul_right_cancel (Nat.pos_of_ne_zero hy₀.1) hm)
    have hr := (hM d hd).2 x hx x' hx' hxx
    rw [(ratio_eq_iff hx'₀.1 hy₀.1).mpr (show x*y = y'*x' by rw [hm, mul_comm]),
      (hT e he).2 y' hy' y hy hyy] at hr
    contradiction
  subst x'
  exact ⟨rfl, congrArg (e * ·) (Nat.mul_left_cancel (Nat.pos_of_ne_zero hx₀.1) hm)⟩

/-- With the colors fixed the maxima on the two sides can be attained
simultaneously. -/
theorem colorSize_attained (K N : ℕ) (P : ℕ → Bool) (R : ℚ → Bool) :
    ∃ A B : Finset ℕ, A ⊆ Icc 1 N ∧ B ⊆ Icc 1 N ∧ Admissible A B ∧ Separated K A B ∧
      A.card = colorSize K N P R true ∧ B.card = colorSize K N P R false := by
  obtain ⟨A, hA, ha⟩ := exists_optimal K N P R true
  obtain ⟨B, hB, hb⟩ := exists_optimal K N P R false
  exact ⟨A, B, hA.subset, hB.subset, hA.admissible hB, hA.separated hB, ha, hb⟩

/-! ## Extracting colors from a separated admissible pair -/

private theorem fits_of_colors (hA : A ⊆ Icc 1 N) (hr : Ratios R i A)
    (hp : ∀ a ∈ A, ∀ p : ℕ, p.Prime → p ∣ a → K < p → P p = i) :
    Fits K N P R i A := by
  let M := fun d : ℕ => (Nat.smoothNumbersUpTo (N / d) (K+1)).filter fun m => d*m ∈ A
  refine ⟨M, ?_, ?_⟩
  · intro d hd
    refine ⟨filter_subset .., ?_⟩
    intro x hx y hy hxy
    obtain ⟨_, hdx⟩ := mem_filter.mp hx
    obtain ⟨hys, hdy⟩ := mem_filter.mp hy
    have hdp := colorPart_pos hd
    have hy₀ := (Nat.mem_smoothNumbersUpTo.mp hys).2.1
    have hdy₀ := (mem_Icc.mp (hA hdy)).1
    rw [(ratio_eq_iff hy₀ (Nat.ne_of_gt hdy₀)).mpr (show x*(d*y) = d*x*y by
      rw [mul_left_comm, mul_assoc])]
    exact hr _ hdx _ hdy (fun h => hxy (Nat.mul_left_cancel hdp h))
  · ext a
    rw [mem_assemble]
    constructor
    · intro ha
      obtain ⟨ha₀, han⟩ := mem_Icc.mp (hA ha)
      obtain ⟨d, m, hdm, hm, hd⟩ := split_number K a ha₀
      have hda : d ∣ a := ⟨m, hdm.symm⟩
      have hd₀ := Nat.pos_of_dvd_of_pos hda ha₀
      have hdn := (Nat.le_of_dvd ha₀ hda).trans han
      refine ⟨d, mem_colorParts.mpr ⟨hdn, Nat.mem_factoredNumbers'.mpr ?_⟩, m,
        mem_filter.mpr ⟨Nat.mem_smoothNumbersUpTo.mpr ⟨?_, hm⟩, hdm.symm ▸ ha⟩, hdm⟩
      · intro p hpr hpd
        exact mem_colorPrimes.mpr ⟨(Nat.le_of_dvd hd₀ hpd).trans hdn, hpr, hd p hpr hpd,
          hp a ha p hpr (hpd.trans hda) (hd p hpr hpd)⟩
      · rw [Nat.le_div_iff_mul_le hd₀, mul_comm, hdm]
        exact han
    · rintro ⟨d, _, m, hm, rfl⟩
      exact (mem_filter.mp hm).2

/-- For extracting colors, every prime and ratio used on the first side gets
the first color. All unused values may be assigned to the second side. -/
theorem exists_fits (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N)
    (had : Admissible A B) (hsep : Separated K A B) :
    ∃ P R, (∀ r : ℚ, R r⁻¹ = R r) ∧ Fits K N P R true A ∧ Fits K N P R false B := by
  classical
  let P := fun p : ℕ => decide (∃ a ∈ A, p ∣ a)
  let R := fun r : ℚ => decide (∃ a ∈ A, ∃ b ∈ A, (a : ℚ) / b = r)
  have inv (r : ℚ) (hr : R r = true) : R r⁻¹ = true := by
    obtain ⟨a, ha, b, hb, h⟩ := of_decide_eq_true hr
    apply decide_eq_true
    exact ⟨b, hb, a, ha, by rw [← h, inv_div]⟩
  refine ⟨P, R, ?_, fits_of_colors hA ?_ ?_, fits_of_colors hB ?_ ?_⟩
  · intro r
    have h := inv r
    have h' := inv r⁻¹
    rw [inv_inv] at h'
    cases e : R r
    · exact Bool.eq_false_iff.mpr (fun hh => (by decide : false ≠ true) (e.symm.trans (h' hh)))
    · exact h e
  · intro a ha b hb _
    exact decide_eq_true ⟨a, ha, b, hb, rfl⟩
  · intro a ha p _ hpa _
    exact decide_eq_true ⟨a, ha, hpa⟩
  · intro b hb b' hb' hne
    apply decide_eq_false
    rintro ⟨a, ha, a', ha', hr⟩
    have ha'₀ := Nat.ne_of_gt (mem_Icc.mp (hA ha')).1
    have hb'₀ := Nat.ne_of_gt (mem_Icc.mp (hB hb')).1
    have h := (ratio_eq_iff ha'₀ hb'₀).mp hr
    rw [mul_comm b] at h
    exact hne (had a ha b' hb' a' ha' b hb h).2.symm
  · intro b hb p hp hpb hkp
    apply decide_eq_false
    rintro ⟨a, ha, hpa⟩
    exact hsep p hp hkp a ha b hb hpa hpb

/-- Exact characterization of separated admissible pairs. -/
theorem separated_iff_fits (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N) :
    Admissible A B ∧ Separated K A B ↔
      ∃ P R, (∀ r : ℚ, R r⁻¹ = R r) ∧ Fits K N P R true A ∧ Fits K N P R false B := by
  constructor
  · exact fun h => exists_fits hA hB h.1 h.2
  · rintro ⟨_, _, _, ha, hb⟩
    exact ⟨ha.admissible hb, ha.separated hb⟩

/-- Every separated admissible pair is dominated in both coordinates by
the two optimal sizes for a single coloring. -/
theorem exists_colors (hA : A ⊆ Icc 1 N) (hB : B ⊆ Icc 1 N)
    (had : Admissible A B) (hsep : Separated K A B) :
    ∃ P R, A.card ≤ colorSize K N P R true ∧ B.card ≤ colorSize K N P R false := by
  obtain ⟨P, R, _, ha, hb⟩ := exists_fits hA hB had hsep
  exact ⟨P, R, ha.card_le, hb.card_le⟩

end Erdos490

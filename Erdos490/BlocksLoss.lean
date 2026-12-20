module

public import Erdos490.BlocksCount

/-!
# The cost of a single block

Measure losses relative to the original sizes `a` and `b`. We multiply
fractions by the common denominator `a*b` throughout this calculation.
-/

@[expose] public section

namespace Erdos490.Blocks

open Finset Real

noncomputable section

variable {U V : Finset ℕ} {N K : ℕ} {a b c δ : ℝ}

/-- The smaller relative cost, multiplied by `a*b`. -/
def charge (a b : ℝ) (U V : Finset ℕ) (p : ℕ) :=
  min ((#(multiples U p) : ℝ) * b) ((#(multiples V p) : ℝ) * a)

private lemma cauchy (ha : 0 < a) (hb : 0 < b) (K : ℕ) (U V : Finset ℕ) :
    (∑ p ∈ block K, charge a b U V p)^2 ≤
      16 * K * (a*b) * (∑ p ∈ block K, (#(multiples U p) : ℝ) * #(multiples V p)) := by
  have h := sum_mul_sq_le_sq_mul_sq (block K) (fun _ ↦ (1 : ℝ)) (charge a b U V)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at h
  refine h.trans ?_
  rw [mul_assoc (16 * (K : ℝ)), mul_sum _ _ (a*b)]
  have hcard : (#(block K) : ℝ) ≤ 16 * K := by
    have h' := card_le_card (show block K ⊆ Ioc K (16*K) from filter_subset _ _)
    rw [Nat.card_Ioc] at h'
    exact_mod_cast h'.trans (Nat.sub_le _ _)
  refine mul_le_mul hcard (sum_le_sum fun p _ ↦ ?_) (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
  unfold charge
  rw [sq]
  refine le_trans (mul_le_mul (min_le_left _ _) (min_le_right _ _) (by positivity)
    (by positivity)) ?_
  exact le_of_eq (by ring)

private lemma charge_le (hK : 0 < K) (hKN : K ≤ N) (hN : 1 < N)
    (hu : U ⊆ Icc 1 N) (hv : V ⊆ Icc 1 N) (had : Admissible U V)
    (hs : Separated (16*K) U V) (ha : 0 < a) (hb : 0 < b)
    (hlower : c * (N : ℝ)^2 / log N ≤ a*b) (hd : 0 ≤ δ) (hcost : 25600 ≤ δ^2 * c * √K) :
    ∑ p ∈ block K, charge a b U V p ≤ δ * a * b := by
  have hl : 0 < log N := log_pos (by exact_mod_cast hN)
  have hk : 0 < (K : ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_right _ (mul_pos hl (Real.sqrt_pos.mpr hk))
  have h₁ := cauchy ha hb K U V
  have h₂ := count_block hK hKN hu hv had hs
  have h₃ := (div_le_iff₀ hl).mp hlower
  calc
    _ ≤ 16 * K * (a*b) * ((∑ p ∈ block K, (#(multiples U p) : ℝ) * #(multiples V p))
          * log N) * √K := by
      rw [← mul_assoc, ← mul_assoc]
      gcongr
    _ ≤ 16 * K * (a*b) * (1600 * (N / (K : ℝ))^2 * √K) * √K := by gcongr
    _ = 25600 * (N : ℝ)^2 * (a*b) := by
      rw [mul_assoc, mul_assoc _ (√K), ← sq, sq_sqrt hk.le]
      field_simp
      ring
    _ ≤ (δ^2 * c * √K) * (N : ℝ)^2 * (a*b) := by gcongr
    _ = δ^2 * √K * (a*b) * (c * (N : ℝ)^2) := by ring
    _ ≤ δ^2 * √K * (a*b) * (a*b * log N) := by gcongr
    _ = _ := by ring

private lemma cost_union {S : Finset ℕ} (W : ℕ → Finset ℕ) (f : ℕ → ℝ)
    (hb : 0 < b) (h : ∀ p ∈ S, (#(W p) : ℝ) * b ≤ f p) :
    (#(S.biUnion W) : ℝ) * b ≤ ∑ p ∈ S, f p := by
  have hw : (#(S.biUnion W) : ℝ) ≤ ∑ p ∈ S, (#(W p) : ℝ) := by
    exact_mod_cast card_biUnion_le (s := S) (t := W)
  refine le_trans (mul_le_mul_of_nonneg_right hw hb.le) ?_
  rw [sum_mul]
  exact sum_le_sum h

private lemma remaining {W : Finset ℕ} (hb : 0 < b)
    (hw : (#W : ℝ) * b ≤ δ * a * b) : (#U : ℝ) - δ * a ≤ #(U \ W) := by
  have h : U ⊆ U \ W ∪ W := by
    intro x hx
    by_cases hx' : x ∈ W
    · exact mem_union_right _ hx'
    exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hx'⟩)
  have hc : (#U : ℝ) ≤ #(U \ W) + (#W : ℝ) := by
    exact_mod_cast (card_le_card h).trans (card_union_le _ _)
  linarith [le_of_mul_le_mul_right hw hb]

/-- Delete the cheaper side for every prime in this block. -/
lemma clear_block (hK : 0 < K) (hKN : K ≤ N) (hN : 1 < N)
    (hu : U ⊆ Icc 1 N) (hv : V ⊆ Icc 1 N) (had : Admissible U V)
    (hs : Separated (16*K) U V) (ha : 0 < a) (hb : 0 < b)
    (hlower : c * (N : ℝ)^2 / log N ≤ a*b) (hd : 0 ≤ δ) (hcost : 25600 ≤ δ^2 * c * √K) :
    ∃ U' V' : Finset ℕ, U' ⊆ U ∧ V' ⊆ V ∧ Separated K U' V' ∧
      (#U : ℝ) - δ * a ≤ #U' ∧ (#V : ℝ) - δ * b ≤ #V' := by
  let left := fun p ↦ (#(multiples U p) : ℝ) * b ≤ (#(multiples V p) : ℝ) * a
  let W := fun p ↦ if left p then multiples U p else ∅
  let Z := fun p ↦ if left p then ∅ else multiples V p
  have h := charge_le hK hKN hN hu hv had hs ha hb hlower hd hcost
  refine ⟨U \ (block K).biUnion W, V \ (block K).biUnion Z, sdiff_subset,
    sdiff_subset, ?_, remaining hb ?_, remaining ha ?_⟩
  · intro p hp hlt u hu' v hv' hpu hpv
    obtain ⟨hu',huw⟩ := mem_sdiff.mp hu'
    obtain ⟨hv',hvz⟩ := mem_sdiff.mp hv'
    by_cases hgt : 16*K < p
    · exact hs p hp hgt u hu' v hv' hpu hpv
    have hmem : p ∈ block K := mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt, le_of_not_gt hgt⟩,hp⟩
    by_cases hleft : left p
    · apply huw
      exact mem_biUnion.mpr ⟨p,hmem,by simpa only [W,hleft, ite_true] using
        (show u ∈ multiples U p from mem_filter.mpr ⟨hu',hpu⟩)⟩
    apply hvz
    exact mem_biUnion.mpr ⟨p,hmem,by simpa only [Z,hleft, ite_false] using
      (show v ∈ multiples V p from mem_filter.mpr ⟨hv',hpv⟩)⟩
  · refine le_trans (cost_union W _ hb ?_) h
    intro p _
    unfold charge W
    split_ifs with hl
    · exact le_of_eq (min_eq_left hl).symm
    simp only [card_empty, Nat.cast_zero, zero_mul]
    positivity
  · rw [mul_right_comm δ b a]
    refine le_trans (cost_union Z _ ha ?_) h
    intro p _
    unfold charge Z
    split_ifs with hl
    · simp only [card_empty, Nat.cast_zero, zero_mul]
      positivity
    exact le_of_eq (min_eq_right (le_of_not_ge hl)).symm

end

end Erdos490.Blocks

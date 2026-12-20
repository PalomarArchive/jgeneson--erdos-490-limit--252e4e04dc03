module

public import Erdos490.TransferInput
public import Erdos490.FibersJump

/-!
# Assigning intervals in order

The tails of the assigned intervals and the tails of the point masses are
initial segments of the same list, read from the right. Both color errors
therefore have the same sign at every threshold.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Real

namespace Erdos490.Transport

variable (f w : ℕ → ℝ) (P : ℕ → Bool)

def atomTail (s : Finset ℕ) (v : ℝ) (i : Bool) : ℝ :=
  ∑ p ∈ s, if P p = i ∧ v < f p then w p else 0

def Piece (E : Set ℝ) : Prop :=
  ∃ s, E = intervals s

theorem Piece.meas {E : Set ℝ} (h : Piece E) : MeasurableSet E := by
  obtain ⟨s, rfl⟩ := h
  exact MeasurableSet.biUnion s.countable_toSet (fun _ _ => measurableSet_Ioc)

theorem piece_empty : Piece ∅ := by
  exact ⟨∅, by simp [intervals]⟩

theorem Piece.add {E : Set ℝ} (h : Piece E) (l r : ℝ) : Piece (E ∪ Ioc l r) := by
  classical
  obtain ⟨s, rfl⟩ := h
  refine ⟨insert (l,r) s, ?_⟩
  simp only [intervals, Finset.set_biUnion_insert, union_comm]

theorem piece_Ioc (l r : ℝ) : Piece (Ioc l r) := by
  simpa using piece_empty.add l r

structure Partition (E : Bool → Set ℝ) (a b : ℝ) : Prop where
  piece : ∀ i, Piece (E i)
  disjoint : Disjoint (E true) (E false)
  cover : E true ∪ E false = Ioc a b

theorem Partition.subset {E : Bool → Set ℝ} {a b : ℝ} (h : Partition E a b) (i : Bool) :
    E i ⊆ Ioc a b := by
  rw [← h.cover]
  cases i
  · exact subset_union_right
  · exact subset_union_left

def monoPart (p : Bool) (a b : ℝ) (i : Bool) : Set ℝ := if p = i then Ioc a b else ∅

theorem one_part (p : Bool) (a b : ℝ) : Partition (monoPart p a b) a b := by
  refine ⟨fun i => ?_, ?_, ?_⟩
  · unfold monoPart
    split
    · exact piece_Ioc _ _
    · exact piece_empty
  · cases p <;> simp [monoPart]
  · cases p <;> simp [monoPart]

theorem extend {E : Bool → Set ℝ} {a c b : ℝ} (h : Partition E a c)
    (hac : a ≤ c) (hcb : c ≤ b) (p : Bool) :
    Partition (fun i => E i ∪ monoPart p c b i) a b := by
  have sep (i : Bool) : Disjoint (E i) (Ioc c b) :=
    Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge (h.subset i hx).2
  refine ⟨fun i => ?_, ?_, ?_⟩
  · dsimp only [monoPart]
    split
    · exact (h.piece i).add _ _
    · simpa using h.piece i
  · cases p <;> simp [monoPart, disjoint_union_right, disjoint_union_left,
      h.disjoint, sep, (sep false).symm]
  · rw [union_union_union_comm, h.cover, (one_part p c b).cover]
    exact Ioc_union_Ioc_eq_Ioc hac hcb

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

def Ordered (s : Finset ℕ) (E : Bool → Set ℝ) : Prop :=
  ∀ v : ℝ, (∀ i, atomTail f w P s v i ≤ μ.real (Ioi v ∩ E i)) ∨
    (∀ i, μ.real (Ioi v ∩ E i) ≤ atomTail f w P s v i)

theorem interval_order (a : ℝ)
    (cut : ∀ {b t : ℝ}, a ≤ b → b ≤ 1 → 0 ≤ t → t ≤ μ.real (Ioc a b) →
      ∃ c ∈ Icc a b, μ.real (Ioc c b) = t)
    (hw : ∀ p, 0 ≤ w p) (s : Finset ℕ) {b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ E, Partition E a b ∧ Ordered f w P μ s E := by
  classical
  induction s using Finset.strongInductionOn generalizing b with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      refine ⟨_, one_part true a b, fun _ => Or.inl fun i => ?_⟩
      simp [atomTail]
    obtain ⟨p,hp,hmax⟩ := Finset.exists_max_image s f h
    have zero {v : ℝ} (h : f p ≤ v) (i : Bool) : atomTail f w P s v i = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      exact ite_eq_right fun e => e.2.not_ge ((hmax x hx).trans h)
    have low (v : ℝ) (hv : v < f p) (i : Bool) :
        atomTail f w P s v i = (if P p = i then w p else 0) +
          atomTail f w P (s.erase p) v i := by
      unfold atomTail
      rw [← Finset.add_sum_erase _ _ hp]
      simp only [hv, and_true]
    have base (v : ℝ) (hv : v < f p) (i : Bool) :
        (if P p = i then w p else 0) ≤ atomTail f w P s v i := by
      rw [low v hv i]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
        ite_nonneg (hw x) le_rfl)
    by_cases fit : w p ≤ μ.real (Ioc a b)
    · obtain ⟨c, ⟨hac,hcb⟩, hc⟩ := cut hab hb (hw p) fit
      obtain ⟨E,hE,ho⟩ := ih _ (Finset.erase_ssubset hp) hac (hcb.trans hb)
      refine ⟨_, extend hE hac hcb (P p), fun v => ?_⟩
      by_cases hv : v < f p
      · by_cases hv' : v < c
        · have add (i : Bool) :
              μ.real (Ioi v ∩ (E i ∪ monoPart (P p) c b i)) =
                (if P p = i then w p else 0) + μ.real (Ioi v ∩ E i) := by
            by_cases hpi : P p = i
            · have incl : Ioc c b ⊆ Ioi v := fun _ hx => hv'.trans hx.1
              have sep : Disjoint (Ioi v ∩ E i) (Ioc c b) :=
                Set.disjoint_left.mpr fun _ hx hy => hy.1.not_ge (hE.subset i hx.2).2
              simp only [monoPart, hpi, ite_true, inter_union_distrib_left,
                inter_eq_self_of_subset_right incl]
              rw [measureReal_union sep measurableSet_Ioc, hc, add_comm]
            · simp [monoPart, hpi]
          rcases ho v with hl | hr
          · left
            intro i
            rw [add, low v hv i]
            exact add_le_add_right (hl i) _
          · right
            intro i
            rw [add, low v hv i]
            exact add_le_add_right (hr i) _
        · right
          intro i
          apply le_trans _ (base v hv i)
          have incl : Ioi v ∩ (E i ∪ monoPart (P p) c b i) ⊆ monoPart (P p) c b i := by
            rintro x ⟨hx, he | he⟩
            · exact ((lt_of_le_of_lt (le_of_not_gt hv') hx).not_ge (hE.subset i he).2).elim
            · exact he
          refine (measureReal_mono (μ := μ) incl).trans ?_
          by_cases hpi : P p = i <;> simp [monoPart, hpi, hc]
      · left
        intro i
        rw [zero (le_of_not_gt hv)]
        exact measureReal_nonneg
    · refine ⟨_, one_part (P p) a b, fun v => ?_⟩
      by_cases hv : v < f p
      · right
        intro i
        refine (measureReal_mono (μ := μ) inter_subset_right).trans (le_trans ?_ (base v hv i))
        by_cases hpi : P p = i <;> simp [monoPart, hpi, le_of_not_ge fit]
      · left
        intro i
        rw [zero (le_of_not_gt hv)]
        exact measureReal_nonneg


def tailSum (s : Finset ℕ) (v : ℝ) : ℝ :=
  ∑ p ∈ s, if v < f p then w p else 0

theorem atom_add (s : Finset ℕ) (v : ℝ) :
    atomTail f w P s v true + atomTail f w P s v false = tailSum f w s v := by
  unfold atomTail tailSum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by cases P p <;> simp

theorem part_add {E : Bool → Set ℝ} {a b : ℝ} (he : Partition E a b) (v : ℝ) :
    μ.real (Ioi v ∩ E true) + μ.real (Ioi v ∩ E false) =
      μ.real (Ioi v ∩ Ioc a b) := by
  rw [← he.cover, inter_union_distrib_left]
  exact (measureReal_union (he.disjoint.mono inter_subset_right inter_subset_right)
    (measurableSet_Ioi.inter (he.piece false).meas)).symm

theorem transport {a b : ℝ}
    (cut : ∀ {d t : ℝ}, a ≤ d → d ≤ 1 → 0 ≤ t → t ≤ μ.real (Ioc a d) →
      ∃ c ∈ Icc a d, μ.real (Ioc c d) = t)
    (hw : ∀ p, 0 ≤ w p) (s : Finset ℕ) (hab : a ≤ b) (hb : b ≤ 1) :
    ∃ E, Partition E a b ∧ ∀ i v, |atomTail f w P s v i - μ.real (Ioi v ∩ E i)| ≤
      |tailSum f w s v - μ.real (Ioi v ∩ Ioc a b)| := by
  obtain ⟨E,he,ho⟩ := interval_order f w P μ a cut hw s hab hb
  refine ⟨E,he,fun i v => ?_⟩
  rw [← atom_add f w P, ← part_add μ he]
  rcases ho v with h | h
  · have ht := h true
    have hf := h false
    rw [abs_of_nonpos (sub_nonpos.mpr (h i)),
        abs_of_nonpos (sub_nonpos.mpr (add_le_add ht hf))]
    cases i <;> linarith
  · have ht := h true
    have hf := h false
    rw [abs_of_nonneg (sub_nonneg.mpr (h i)),
        abs_of_nonneg (sub_nonneg.mpr (add_le_add ht hf))]
    cases i <;> linarith

end Erdos490.Transport

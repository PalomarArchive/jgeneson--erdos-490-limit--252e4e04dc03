module

public import Erdos490.IntervalTransport

/-!
# Restricting a tail estimate to a fixed coloring

The constant in this direction can depend on the number of intervals.
Inclusion and exclusion avoids any disjointness condition on the list.
-/

@[expose] public section

noncomputable section
open MeasureTheory Set Real

namespace Erdos490.Transport

variable {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  {δ : ℝ}

def intervalCost : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 + 2 * intervalCost k

theorem intervalCost_nonneg (k : ℕ) : 0 ≤ intervalCost k := by
  induction k with
  | zero => simp [intervalCost]
  | succ k ih => rw [intervalCost]; positivity

theorem diff_interval (hd : 0 ≤ δ)
    (he : ∀ v : ℝ, |μ.real (Ioi v) - ν.real (Ioi v)| ≤ δ) (a b : ℝ) :
    |μ.real (Ioc a b) - ν.real (Ioc a b)| ≤ 2 * δ := by
  by_cases h : a ≤ b
  · have hsub : Ioi b ⊆ Ioi a := Ioi_subset_Ioi h
    rw [← Ioi_sdiff_Ioi, measureReal_sdiff hsub measurableSet_Ioi,
      measureReal_sdiff hsub measurableSet_Ioi]
    have ea := abs_le.mp (he a)
    have eb := abs_le.mp (he b)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp [Ioc_eq_empty (not_lt_of_ge (le_of_not_ge h : b ≤ a)), hd]

theorem diff_intervals (hd : 0 ≤ δ)
    (he : ∀ v : ℝ, |μ.real (Ioi v) - ν.real (Ioi v)| ≤ δ)
    (s : Finset (ℝ × ℝ)) (a b : ℝ) :
    |μ.real (intervals s ∩ Ioc a b) - ν.real (intervals s ∩ Ioc a b)| ≤
    intervalCost s.card * δ := by
  classical
  induction s using Finset.induction_on generalizing a b with
  | empty => simp [intervals, intervalCost]
  | @insert x s hx ih =>
    have hu : intervals (insert x s) ∩ Ioc a b =
        intervals s ∩ Ioc a b ∪ Ioc (max x.1 a) (min x.2 b) := by
      simp only [intervals, Finset.set_biUnion_insert, union_inter_distrib_right,
        Ioc_inter_Ioc, union_comm]
    have hm (m : Measure ℝ) [IsFiniteMeasure m] :=
      measureReal_union_add_inter (s := intervals s ∩ Ioc a b)
        (μ := m) (measurableSet_Ioc (a := max x.1 a) (b := min x.2 b))
    have h1 := hm μ
    have h2 := hm ν
    rw [inter_assoc, Ioc_inter_Ioc] at h1 h2
    have hi := abs_le.mp (ih a b)
    have hj := abs_le.mp (ih (max a (max x.1 a)) (min b (min x.2 b)))
    have hk := abs_le.mp (diff_interval hd he (max x.1 a) (min x.2 b))
    rw [hu, Finset.card_insert_of_notMem hx, intervalCost]
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem diff_restrict (hd : 0 ≤ δ)
    (he : ∀ v : ℝ, |μ.real (Ioi v) - ν.real (Ioi v)| ≤ δ)
    {s : Finset (ℝ × ℝ)} {d : ℝ} (hs : intervals s ⊆ Ioc d 1) (v : ℝ) :
    |μ.real (Ioi v ∩ intervals s) - ν.real (Ioi v ∩ intervals s)| ≤
      intervalCost s.card * δ := by
  have hp : Ioi v ∩ intervals s = intervals s ∩ Ioc (max d v) 1 := by
    rw [← Ioc_inter_Ioi, ← inter_assoc, inter_eq_self_of_subset_left hs, inter_comm]
  rw [hp]
  exact diff_intervals hd he _ _ _

theorem diff_complement (hd : 0 ≤ δ)
    (he : ∀ v : ℝ, |μ.real (Ioi v) - ν.real (Ioi v)| ≤ δ)
    {s : Finset (ℝ × ℝ)} {a : ℝ} (hs : intervals s ⊆ Ioc a 1) (v : ℝ) :
    |μ.real (Ioi v ∩ (Ioc a 1 \ intervals s)) - ν.real (Ioi v ∩ (Ioc a 1 \ intervals s))| ≤
      (2+intervalCost s.card) * δ := by
  have hm := (show Piece (intervals s) from ⟨s,rfl⟩).meas
  have hq : Ioi v ∩ (Ioc a 1 \ intervals s) =
      Ioc (max a v) 1 \ (Ioi v ∩ intervals s) := by
    rw [← Ioc_inter_Ioi]
    ext y
    simp only [mem_inter_iff, mem_sdiff]
    tauto
  have hi : Ioi v ∩ intervals s ⊆ Ioc (max a v) 1 := by
    rw [← Ioc_inter_Ioi]
    exact fun _ hx => ⟨hs hx.2,hx.1⟩
  rw [hq, measureReal_sdiff hi (measurableSet_Ioi.inter hm),
    measureReal_sdiff hi (measurableSet_Ioi.inter hm)]
  have h1 := abs_le.mp (diff_interval hd he (max a v) 1)
  have h2 := abs_le.mp (diff_restrict hd he hs v)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Erdos490.Transport

module

public import Erdos490.Large

/-!
# Matching the two colors

In the forward direction, assign intervals to the primes in order. In the
reverse direction, read a fixed union of intervals at the logarithms of the
primes. Only the latter estimate depends on the number of intervals.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped Classical

namespace Erdos490.Transport

variable {K N : ℕ} {a : ℝ}

theorem colored_large (hk : log K ≤ a * log N) (P : ℕ → Bool) (i : Bool) :
    ((colorPrimes K N P i).filter fun p : ℕ => a * log N < log p) =
      (large N a).filter (fun p => P p = i) := by
  ext p
  simp only [large, Finset.mem_filter, mem_colorPrimes, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hp,pp,_,hi⟩,hl⟩
    exact ⟨⟨⟨hp,pp⟩,hl⟩,hi⟩
  · rintro ⟨⟨⟨hp,pp⟩,hl⟩,hi⟩
    refine ⟨⟨hp,pp,?_,hi⟩,hl⟩
    by_contra! h
    have hpos : 0 < (p:ℝ) := by exact_mod_cast pp.pos
    exact hl.not_ge ((log_le_log hpos (by exact_mod_cast h : (p:ℝ) ≤ K)).trans hk)

theorem large_mem (hL : 0 < log N) {p : ℕ} (hp : p ∈ large N a) :
    log p / log N ∈ Ioc a 1 := by
  obtain ⟨h,ha⟩ := Finset.mem_filter.mp hp
  obtain ⟨hn,pp⟩ := Nat.mem_primesLE.mp h
  exact ⟨(lt_div_iff₀ hL).mpr ha, (div_le_one hL).mpr
    (log_le_log (by exact_mod_cast pp.pos) (by exact_mod_cast hn))⟩

def Matched (N : ℕ) (a : ℝ) (P : ℕ → Bool) (C : Bool → Color) (B : ℝ) : Prop :=
  ∀ i v, |(primeIntensity ((large N a).filter fun p => P p = i) (log N)).real (Ioi v) -
    ((C i).intensity 0 1).real (Ioi v)| ≤ B * (a / log N)

variable (ha : 0 < a)
    (he : ∀ v, |(primeIntensity (large N a) (log N)).real (Ioi v) -
      (refMeasure ha).real (Ioi v)| ≤ a / log N)
include he

theorem assign_intervals (ha₁ : a ≤ 1) (P : ℕ → Bool) :
    ∃ C : Bool → Color, Matched N a P C 1 ∧
      (∀ u, a < u → u ≤ 1 → (C true).b u + (C false).b u = 1) ∧
      ∀ i, (∀ u, u ≤ a → (C i).b u = 0) ∧
        (∃ s, (C i).b = (intervals s).indicator (fun _ => (1:ℝ))) := by
  obtain ⟨E,hp,h⟩ := transport (fun p => log p / log N) (fun p => (p:ℝ)⁻¹)
    P (refMeasure ha) (ref_cut ha) (fun _ => by positivity) (large N a) ha₁ le_rfl
  let C := fun i => Color.ofSet (E i) (hp.piece i).meas ha (hp.subset i)
  refine ⟨C,?_,?_,?_⟩
  · intro i v
    have hd := h i v
    have hr : (refMeasure ha).restrict (Ioc a 1) = refMeasure ha :=
      (restrict_eq ha measurableSet_Ioc Subset.rfl).symm
    rw [atom_eq, ← measureReal_restrict_apply measurableSet_Ioi, ← restrict_eq ha
      (hp.piece i).meas (hp.subset i), ← measureReal_restrict_apply measurableSet_Ioi, hr] at hd
    rw [one_mul]
    refine hd.trans ?_
    simpa only [prime_real, mem_Ioi, tailSum] using he v
  · intro u hl hu
    have hm : u ∈ E true ∪ E false := hp.cover.symm ▸ (show u ∈ Ioc a 1 from ⟨hl,hu⟩)
    rcases hm with h | h
    · have hn := Set.disjoint_left.mp hp.disjoint h
      simp [C, Color.ofSet,h,hn]
    · have hn := Set.disjoint_left.mp hp.disjoint.symm h
      simp [C, Color.ofSet,h,hn]
  · intro i
    obtain ⟨s,hs⟩ := hp.piece i
    refine ⟨fun u hu => indicator_of_notMem (fun h => hu.not_gt ((hp.subset i) h).1) (fun _ => (1:ℝ)),s,?_⟩
    exact congrArg (fun T : Set ℝ => T.indicator (fun _ => (1:ℝ))) hs

theorem read_intervals (hL : 0 < log N) (r : Bool) {s : Finset (ℝ × ℝ)}
    (hs : intervals s ⊆ Ioc a 1) :
    ∃ (Q : ℕ → Bool) (C : Bool → Color), Matched N a Q C (2 + intervalCost s.card) ∧
      (C r).b = (intervals s).indicator (fun _ => (1:ℝ)) ∧
      (C (!r)).b = (Ioc a 1 \ intervals s).indicator (fun _ => (1:ℝ)) := by
  have hm := (show Piece (intervals s) from ⟨s,rfl⟩).meas
  let Q := fun p : ℕ => if log p / log N ∈ intervals s then r else !r
  let E := fun i : Bool => if i = r then intervals s else Ioc a 1 \ intervals s
  have hE (i : Bool) : E i ⊆ Ioc a 1 := by
    unfold E
    split
    · exact hs
    · exact sdiff_subset
  have meas (i : Bool) : MeasurableSet (E i) := by
    unfold E
    split
    · exact hm
    · exact measurableSet_Ioc.diff hm
  let C := fun i => Color.ofSet (E i) (meas i) ha (hE i)
  refine ⟨Q,C,?_,by simp [C,Color.ofSet,E],by simp [C,Color.ofSet,E]⟩
  intro i v
  have heq : (primeIntensity ((large N a).filter fun p => Q p = i) (log N)).real (Ioi v) =
      (primeIntensity (large N a) (log N)).real (Ioi v ∩ E i) := by
    rw [prime_real,prime_real,Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    have h0 := large_mem hL hp
    by_cases hh : log p / log N ∈ intervals s <;>
      cases r <;> cases i <;> simp [Q,E,hh,h0]
  dsimp only [C]
  rw [heq, restrict_eq, measureReal_restrict_apply measurableSet_Ioi]
  have hd : 0 ≤ a / log N := by positivity
  unfold E
  split
  · exact (diff_restrict hd he hs v).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num)) hd)
  · exact diff_complement hd he hs v

end Erdos490.Transport

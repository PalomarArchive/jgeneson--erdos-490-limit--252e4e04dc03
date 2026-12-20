module

public import Erdos490.IntervalReverse

/-!
# Logarithmic interval masses and atom sums

The comparison uses right tails of the measures, keeping the left endpoint
open. All identities use the same convention at an atom.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real
open scoped ENNReal Classical

namespace Erdos490.Transport

variable {a : ℝ} (ha : 0 < a)

def refMeasure : Measure ℝ :=
  (Color.ofSet (Ioc a 1) measurableSet_Ioc ha Subset.rfl).intensity 0 1

instance finite_ref : IsFiniteMeasure (refMeasure ha) := by unfold refMeasure; infer_instance

theorem intensity_eq {E : Set ℝ} (hm : MeasurableSet E) (hE : E ⊆ Ioc a 1) :
    (Color.ofSet E hm ha hE).intensity 0 1 =
      (volume.restrict E).withDensity (fun x : ℝ => ENNReal.ofReal x⁻¹) := by
  have he : E ⊆ Ioc (0:ℝ) 1 := fun _ hx => ⟨ha.trans (hE hx).1, (hE hx).2⟩
  have eq : (fun u => ENNReal.ofReal ((Color.ofSet E hm ha hE).b u / u)) =
      E.indicator (fun x : ℝ => ENNReal.ofReal x⁻¹) := by
    ext u
    by_cases hu : u ∈ E <;> simp [Color.ofSet,hu,one_div]
  rw [Color.intensity, eq, withDensity_indicator hm, Measure.restrict_restrict_of_subset he]

theorem ref_eq :
    refMeasure ha = (volume.restrict (Ioc a 1)).withDensity
      (fun x : ℝ => ENNReal.ofReal x⁻¹) :=
  intensity_eq ha measurableSet_Ioc Subset.rfl

theorem restrict_eq {E : Set ℝ} (hm : MeasurableSet E) (hE : E ⊆ Ioc a 1) :
    (Color.ofSet E hm ha hE).intensity 0 1 = (refMeasure ha).restrict E := by
  rw [ref_eq, restrict_withDensity hm, Measure.restrict_restrict_of_subset hE,
    intensity_eq]

theorem ref_interval {b c : ℝ} (hb : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    (refMeasure ha).real (Ioc b c) = log c - log b := by
  have hE : Ioc b c ⊆ Ioc a 1 := fun _ h => ⟨hb.trans_lt h.1,h.2.trans hc⟩
  have h0 : Ioc b c ⊆ Ioc (0:ℝ) 1 := fun _ h => ⟨ha.trans (hE h).1,(hE h).2⟩
  have hb' := ha.trans_le hb
  have hc' := hb'.trans_le hbc
  have eq : (fun u => (Color.ofSet (Ioc b c) measurableSet_Ioc ha hE).b u / u) =
      (Ioc b c).indicator (fun x : ℝ => x⁻¹) := by
    ext u
    by_cases hu : u ∈ Ioc b c <;> simp [Color.ofSet,hu,one_div]
  have hu : (0 : ℝ) ∉ uIcc b c := by
    rw [uIcc_of_le hbc]
    exact fun h => hb'.not_ge h.1
  rw [← measureReal_restrict_apply_univ, ← restrict_eq ha measurableSet_Ioc hE,
    Color.intensity_mass _ le_rfl, eq, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset h0, ← intervalIntegral.integral_of_le hbc,
    integral_inv hu, log_div hc'.ne' hb'.ne']

theorem ref_cut {b t : ℝ} (hb : a ≤ b) (hu : b ≤ 1) (ht : 0 ≤ t)
    (ht' : t ≤ (refMeasure ha).real (Ioc a b)) :
    ∃ c ∈ Icc a b, (refMeasure ha).real (Ioc c b) = t := by
  rw [ref_interval ha le_rfl hb hu] at ht'
  have hbp := ha.trans_le hb
  have hac : a ≤ exp (log b-t) := (log_le_iff_le_exp ha).mp (by linarith)
  have hcb : exp (log b-t) ≤ b := (le_log_iff_exp_le hbp).mp (by linarith)
  exact ⟨_,⟨hac,hcb⟩,by rw [ref_interval ha hac hcb hu,log_exp]; ring⟩

theorem ref_tail {v : ℝ} (ha1 : a ≤ 1) (hv : v ≤ 1) :
    (refMeasure ha).real (Ioi v) = -log (max a v) := by
  have hr : (refMeasure ha).restrict (Ioc a 1) = refMeasure ha :=
    (restrict_eq ha measurableSet_Ioc Subset.rfl).symm
  rw [← hr, measureReal_restrict_apply measurableSet_Ioi, inter_comm,
    Ioc_inter_Ioi, ref_interval ha (le_max_left _ _) (max_le ha1 hv) le_rfl, log_one,
    zero_sub]

theorem prime_real (s : Finset ℕ) (L : ℝ) (E : Set ℝ) :
    (primeIntensity s L).real E =
      ∑ p ∈ s, if log p / L ∈ E then (p:ℝ)⁻¹ else 0 := by
  classical
  rw [Measure.real_def, primeIntensity, Measure.finsetSum_apply, ENNReal.toReal_sum
    (fun p _ => measure_ne_top (primeAtom p L) E)]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases h : log p / L ∈ E <;>
    simp [primeAtom, Measure.smul_apply, Measure.dirac_apply, h, ENNReal.toReal_ofReal]

theorem atom_eq (s : Finset ℕ) (L v : ℝ) (P : ℕ → Bool) (i : Bool) :
    atomTail (fun p => log p / L) (fun p => (p:ℝ)⁻¹) P s v i =
      (primeIntensity (s.filter fun p => P p = i) L).real (Ioi v) := by
  rw [prime_real, Finset.sum_filter]
  simp only [atomTail, mem_Ioi, ite_and]

end Erdos490.Transport

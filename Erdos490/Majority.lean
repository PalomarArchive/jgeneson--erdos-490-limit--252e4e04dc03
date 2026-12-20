module

public import Erdos490.FourierDecay

/-!
# Choosing a stable color

Select a subsequence with an eventual majority color on every fixed dyadic
interval. The threshold for a majority may depend on the interval.
-/

@[expose] public section

namespace Erdos490

open Set Filter MeasureTheory Topology

theorem majority_subsequence (P : ℕ → ℕ → Bool → Prop)
    (h : ∀ k, ∀ᶠ j in atTop, P j k true ∨ P j k false) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ i : Bool, {k | ∀ᶠ j in atTop, P (φ j) k i}.Infinite := by
  classical
  let a := fun j k => decide (P j k true)
  obtain ⟨w, φ, hm, hw⟩ := CompactSpace.tendsto_subseq a
  refine ⟨φ, hm, ?_⟩
  have hev (k : ℕ) : ∀ᶠ j in atTop, P (φ j) k (w k) := by
    have hl : ∀ᶠ j in atTop, a (φ j) k = w k :=
      (tendsto_pi_nhds.mp hw k).eventually
        (show ∀ᶠ t in 𝓝 (w k), t = w k from
          (isOpen_discrete ({w k} : Set Bool)).eventually_mem (mem_singleton (w k)))
    filter_upwards [hl, hm.tendsto_atTop.eventually (h k)] with j ha hj
    rw [← ha]
    by_cases hp : P (φ j) k true
    · simp [a, hp]
    · simpa [a, hp] using (hj.resolve_left hp)
  have hinf : ({k | w k = true} ∪ {k | w k = false}).Infinite := by
    apply Set.infinite_univ.mono
    intro k _
    change w k = true ∨ w k = false
    cases w k <;> simp
  have lift (i : Bool) (hi : {k | w k = i}.Infinite) :
      {k | ∀ᶠ j in atTop, P (φ j) k i}.Infinite := by
    refine hi.mono ?_
    intro k hk
    change w k = i at hk
    rw [← hk]
    exact hev k
  rcases Set.infinite_union.mp hinf with ht | hf
  · exact ⟨true, lift true ht⟩
  · exact ⟨false, lift false hf⟩

/-- Apply the diagonal argument to two complementary interval indicators.
No regularity in the index j or uniform rate in the cutoff is required. -/
theorem occupied_subsequence (b : ℕ → Bool → ℝ → ℝ) (a : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 0))
    (hi : ∀ j i, Integrable (b j i))
    (hb : ∀ j u, a j < u → u ≤ 1 → b j true u + b j false u = 1) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ i : Bool, (occupied fun j => b (φ j) i).Infinite := by
  let P := fun j k i =>
    radius k / 2 ≤ ∫ u in Ioc (radius k) (2 * radius k), b j i u
  apply majority_subsequence P
  intro k
  filter_upwards [ha.eventually (gt_mem_nhds (radius_pos k))] with j hj
  have r : 2 * radius k ≤ 1 := by
    unfold radius
    rw [pow_succ]
    linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := k)]
  let I := Ioc (radius k) (2 * radius k)
  have eq : (∫ u in I, b j true u) + (∫ u in I, b j false u) = radius k := by
    rw [← integral_add (hi j true).integrableOn (hi j false).integrableOn]
    calc
      _ = ∫ _u in I, (1:ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro u hu
        exact hb j u (lt_trans hj hu.1) (hu.2.trans r)
      _ = radius k := by
        rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le]
        · ring
        · linarith [radius_pos k]
  unfold P
  by_contra! hc
  unfold I at eq
  linarith

end Erdos490

module

public import Erdos490.Primes
public import Erdos490.TransferProduct
public import Erdos490.TransferColors
public import Erdos490.Majority
public import Erdos490.FourierContinuity

/-!
# The comparison lemma

A hypothetical failure supplies arbitrarily large old sizes at which
arbitrarily large new sizes fail. After taking a subsequence with a stable
blue color, fix an old partition whose targets lie inside the required
window. The comparison at all sufficiently large new sizes contradicts
the choice of that partition.
-/

@[expose] public section
noncomputable section

open Filter Real Set Topology

namespace Erdos490

/-- Deduce the transfer from the two one-sided interval approximations. -/
theorem transfers_of_approx {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (ha' : ∀ᶠ N in atTop, 0 < a N)
    (hf : ∀ K, 2 ≤ K → ForwardApprox a K)
    (hr : ∀ K, 2 ≤ K → ReverseApprox a K) : Transfers := by
  obtain ⟨L,_,hL⟩ := Primes.mertens_limit
  unfold Transfers
  intro K hk
  have hfor := hf K hk
  have hrev := hr K hk
  intro ε hε
  obtain ⟨η,hη,hη',hprod⟩ := density_tolerance K hε ⟨L,hL⟩
  let Bad (N : ℕ) (P : ℕ → Bool) (R : ℚ → Bool) :=
    ¬ ∀ᶠ X : ℕ in atTop, ∃ Q, densityProduct K N P R ≤ densityProduct K X Q R + ε
  by_contra hn
  have freq : ∃ᶠ N : ℕ in atTop, ∃ P R, Bad N P R := by
    intro hc
    apply hn
    filter_upwards [hc] with N hN
    intro P R _
    exact of_not_not (fun h => hN ⟨P,R,h⟩)
  let w (k : ℕ) := 1 / ((k:ℝ)+1)
  have hw : Tendsto w atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hs (k : ℕ) :
      ∃ (N : ℕ) (P : ℕ → Bool) (R : ℚ → Bool) (C : Bool → Color),
        k ≤ N ∧ Bad N P R ∧
        (∀ u, a N < u → u ≤ 1 → (C true).b u + (C false).b u = 1) ∧
        ∀ i, (∀ u, u ≤ a N → (C i).b u = 0) ∧
          (∃ s, (C i).b = (intervals s).indicator (fun _ => (1:ℝ))) ∧
          ∃ t ∈ Icc (1-w k) (1:ℝ), colorDensity K N P R i 1 ≤ (C i).q t + w k := by
    obtain ⟨N, ⟨P,R,hbad⟩, hk, hN⟩ :=
      (freq.and_eventually ((eventually_ge_atTop k).and
        (hfor (w k) (by unfold w; positivity)))).exists
    obtain ⟨C,hc⟩ := hN P R
    exact ⟨N,P,R,C,hk,hbad,hc⟩
  choose N P R C h using hs
  have hN : Tendsto N atTop atTop :=
    tendsto_atTop_mono (fun k => (h k).1) tendsto_id
  obtain ⟨φ,hφ,i,hocc⟩ := occupied_subsequence (fun k i => (C k i).b)
    (fun k => a (N k)) (ha.comp hN) (fun k i => (C k i).integrable)
    (fun k => (h k).2.2.1)
  obtain ⟨ρ,hρ,hcont⟩ := Color.continuity_estimate (fun j => C (φ j) i) hocc hη
  let δ := min (ρ/4) (1/2)
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : δ ≤ 1/2 := min_le_right _ _
  have hδρ : 4*δ ≤ ρ := by linarith [show δ ≤ ρ/4 from min_le_left _ _]
  have hp : ∀ᶠ j in atTop, 0 < a (N (φ j)) ∧ 2*a (N (φ j)) ≤ 1 ∧
      2*a (N (φ j)) ≤ η*δ ∧ w (φ j) ≤ δ ∧ w (φ j) ≤ η := by
    apply hφ.tendsto_atTop.eventually (p := fun k => 0 < a (N k) ∧ 2*a (N k) ≤ 1 ∧
      2*a (N k) ≤ η*δ ∧ w k ≤ δ ∧ w k ≤ η)
    filter_upwards [hN.eventually ha', (ha.comp hN).eventually (gt_mem_nhds
        (by positivity : (0:ℝ) < 1/2)),
      (ha.comp hN).eventually (gt_mem_nhds (by positivity : 0 < η*δ/2)),
      hw.eventually (gt_mem_nhds hδ),hw.eventually (gt_mem_nhds hη)] with k hk u v w₁ w₂
    dsimp only [Function.comp_apply] at u v
    exact ⟨hk, by linarith, by linarith, w₁.le, w₂.le⟩
  obtain ⟨j, ⟨ha₀,ha₁,ha₂,hw₁,hw₂⟩, hc,hcompare⟩ :=
    (hp.and (hcont.and ((hN.comp hφ.tendsto_atTop).eventually hprod))).exists
  let k := φ j
  obtain ⟨_,hbad,hcover,hc'⟩ := h k
  have bound (l : Bool) : colorDensity K (N k) (P k) (R k) l 1 ≤ 2 := by
    obtain ⟨t, _, hq⟩ := (hc' l).2.2
    exact hq.trans ((add_le_add ((C k l).q_mem t).2 (hw₂.trans hη')).trans (by norm_num))
  apply hbad
  have moved : ∀ᶠ X : ℕ in atTop, ∃ Q, ∀ l,
      colorDensity K (N k) (P k) (R k) l 1 ≤ colorDensity K X Q (R k) l 1 + 4*η := by
    refine move_colors ha ha' hrev (!i) (C k) hη hδ hδ' ha₀ ha₁ ha₂ hcover ?_ ?_
    · intro l
      obtain ⟨h₀,h₁,t,ht,hq⟩ := hc' l
      exact ⟨h₀,h₁,t,⟨(sub_le_sub_left hw₁ _).trans ht.1, ht.2⟩,
        hq.trans (add_le_add le_rfl hw₂)⟩
    · rw [Bool.not_not]
      exact fun x y hxy => hc x y (hxy.trans hδρ)
  filter_upwards [moved, hcompare] with X hm hX
  obtain ⟨Q,hQ⟩ := hm
  exact ⟨Q,hX (P k) Q (R k) bound hQ⟩

end Erdos490

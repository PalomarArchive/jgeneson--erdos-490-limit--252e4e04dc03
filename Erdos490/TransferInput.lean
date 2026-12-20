module

public import Erdos490.FibersDensity
public import Erdos490.FourierDensity

/-!
# Targets near one

For an upper bound at the old table size, one good target in each color
suffices. For a lower bound at the new table size, the target for each
color may be anywhere in the prescribed window.
-/

@[expose] public section

noncomputable section
open Filter Set

namespace Erdos490

def intervals (s : Finset (ℝ × ℝ)) : Set ℝ :=
  ⋃ ab ∈ s, Ioc ab.1 ab.2

def ForwardApprox (a : ℕ → ℝ) (K : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop, ∀ (P : ℕ → Bool) (R : ℚ → Bool),
    ∃ C : Bool → Color,
      (∀ u, a N < u → u ≤ 1 → (C true).b u + (C false).b u = 1) ∧
      ∀ i, (∀ u, u ≤ a N → (C i).b u = 0) ∧
        (∃ s, (C i).b = (intervals s).indicator (fun _ => (1:ℝ))) ∧
        ∃ t ∈ Icc (1-η) (1:ℝ), colorDensity K N P R i 1 ≤ (C i).q t + η

def ReverseApprox (a : ℕ → ℝ) (K : ℕ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ (R : ℚ → Bool) (r : Bool) (s : Finset (ℝ × ℝ)) (d : ℝ),
    0 < d → intervals s ⊆ Ioc d 1 →
    ∀ᶠ X : ℕ in atTop, ∃ (Q : ℕ → Bool) (C : Bool → Color),
      (C r).b = (intervals s).indicator (fun _ => (1:ℝ)) ∧
      (C (!r)).b = (Ioc (a X) 1 \ intervals s).indicator (fun _ => (1:ℝ)) ∧
      ∀ i, ∃ t ∈ Icc (1-η) (1:ℝ), (C i).q t ≤ colorDensity K X Q R i 1 + η

end Erdos490

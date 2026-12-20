module

public import Mathlib

/-!
# Sets with distinct cross products

A prime greater than the cutoff may divide members of at most one set in a
separated pair. The admissibility condition follows the quantifier order
in the limit variant of Erdős Problem 490.
-/

@[expose] public section

namespace Erdos490

/-- All products with one entry from each side are distinct. -/
def Admissible (A B : Finset ℕ) : Prop :=
  ∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
    a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂

/-- No prime above `K` divides a member of both sets. -/
def Separated (K : ℕ) (A B : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → K < p → ∀ a ∈ A, ∀ b ∈ B, p ∣ a → p ∣ b → False

end Erdos490

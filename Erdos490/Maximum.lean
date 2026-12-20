module

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0
Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
/- The supremum in sup_eq_M and the target in limit_iff are adapted from
FormalConjectures/ErdosProblems/490.lean. The reductions and proofs are additions. -/
public import Erdos490.Basic

/-!
# The extremal function for distinct cross products

We take a finite maximum before casting to the reals. The supremum in the
question agrees with this maximum even when the interval is empty.
-/

@[expose] public section

namespace Erdos490

open Finset Filter Topology

noncomputable section

def pairs (N : ℕ) : Finset (Finset ℕ × Finset ℕ) := by
  classical
  exact ((Icc 1 N).powerset ×ˢ (Icc 1 N).powerset).filter fun s => Admissible s.1 s.2

private theorem pair_mem {N : ℕ} {A B : Finset ℕ} :
    (A, B) ∈ pairs N ↔ A ⊆ Icc 1 N ∧ B ⊆ Icc 1 N ∧ Admissible A B := by
  classical
  simp [pairs, and_assoc]

/-- Maximum cardinality product over admissible pairs in the positive interval. -/
def M (N : ℕ) : ℝ := ((pairs N).sup (fun s => s.1.card * s.2.card) : ℕ)

theorem le_M {N : ℕ} {A B : Finset ℕ} (ha : A ⊆ Icc 1 N)
    (hb : B ⊆ Icc 1 N) (hab : Admissible A B) :
    (A.card : ℝ) * B.card ≤ M N := by
  have h := pair_mem.mpr ⟨ha, hb, hab⟩
  unfold M
  exact_mod_cast (Finset.le_sup (f := fun s : Finset ℕ × Finset ℕ =>
    s.1.card * s.2.card) h)

theorem M_attained (N : ℕ) :
    ∃ A B : Finset ℕ, A ⊆ Icc 1 N ∧ B ⊆ Icc 1 N ∧ Admissible A B ∧
      M N = (A.card : ℝ) * B.card := by
  have h : (pairs N).Nonempty := ⟨(∅, ∅), pair_mem.mpr (by simp [Admissible])⟩
  obtain ⟨⟨A,B⟩, hm, he⟩ := (pairs N).exists_mem_eq_sup h (fun s => s.1.card * s.2.card)
  obtain ⟨ha, hb, had⟩ := pair_mem.mp hm
  refine ⟨A, B, ha, hb, had, ?_⟩
  unfold M
  rw [he, Nat.cast_mul]

theorem M_nonneg (N : ℕ) : 0 ≤ M N := by
  unfold M
  positivity

/-- The expression appearing in the limit variant of Erdős Problem 490. -/
def normalized (N : ℕ) : ℝ := M N * Real.log N / N ^ 2

theorem sup_eq_M (N : ℕ) :
    sSup {x : ℝ | ∃ A B : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
      (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
        a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
      x = A.card * B.card} = M N := by
  apply IsGreatest.csSup_eq
  constructor
  · exact M_attained N
  · rintro x ⟨A, B, ha, hb, had, rfl⟩
    exact le_M ha hb had

/-- Exact statement comparison. The original supremum has no implicit
restriction to separated pairs. -/
theorem limit_iff :
    (∃ L : ℝ, Tendsto (fun N : ℕ =>
      (sSup {x : ℝ | ∃ A B : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
        (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B,
          a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
        x = A.card * B.card}) * Real.log N / N ^ 2) atTop (𝓝 L)) ↔
    ∃ L : ℝ, Tendsto normalized atTop (𝓝 L) := by
  simp only [sup_eq_M]
  rfl

end

end Erdos490

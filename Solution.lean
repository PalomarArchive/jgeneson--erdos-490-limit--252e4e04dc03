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
/- Statement from FormalConjectures/ErdosProblems/490.lean, erdos_490.variants.limit. -/
public import Erdos490

/-!
# The limit question in Erdős Problem 490

Choose rows and columns of the multiplication table on 1 through N so
that the entries at their intersections are all distinct. Let M(N) be
the largest number of entries that can be chosen this way. Then
M(N) log(N) / N² tends to a real limit. The statement asks for existence
and leaves the value of the limit open.
-/

@[expose] public section
open Filter
namespace Erdos490

/-- The normalized maximum converges. -/
theorem erdos_490.variants.limit : ∃ L : ℝ, Tendsto (fun N : ℕ =>
    (sSup {x : ℝ | ∃ A B : Finset ℕ, A ⊆ Finset.Icc 1 N ∧ B ⊆ Finset.Icc 1 N ∧
      (∀ a₁ ∈ A, ∀ b₁ ∈ B, ∀ a₂ ∈ A, ∀ b₂ ∈ B, a₁ * b₁ = a₂ * b₂ → a₁ = a₂ ∧ b₁ = b₂) ∧
      x = A.card * B.card}) * Real.log N / N ^ 2) atTop (nhds L) := by
  obtain ⟨c, _, hc⟩ := positive_limit
  exact limit_iff.mpr ⟨c, hc⟩

end Erdos490

module
public import Tail
public import Conjectures.Erdos272.Statement

/-! This is the exact statement of the linear-error variant in the upstream problem.
The result for all sufficiently large N is a direct application of the proof in
Conjectures.Erdos272.Statement, with no hypothesis on the remaining finite cases. -/

@[expose] public section
open Filter Asymptotics Finset

namespace Erdos272

theorem eventual_formula :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, maxArithInterCard N = erdos_272.answer N := by
  obtain ⟨N₀,h⟩ := Conjectures.Erdos272.erdos_272_eventual
  exact ⟨N₀, fun n hn => (statement_equiv _ _).mpr (h n hn)⟩

theorem erdos_272.variants.szabo_strong :
    (fun N ↦ (maxArithInterCard N - N ^ 2 / 2 : ℝ)) =O[atTop] fun N : ℕ ↦ (N : ℝ) := by
  obtain ⟨N₀,h⟩ := eventual_formula
  exact strong_of_tail h

end Erdos272

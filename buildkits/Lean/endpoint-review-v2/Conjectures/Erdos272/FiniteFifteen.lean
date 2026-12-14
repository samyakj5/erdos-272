module

public import Conjectures.Erdos272.FiniteFourteen
public import Conjectures.Erdos272.TileFifteen

/-! The exact answer on each positive board through size 15. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


theorem upper_to_15 {n : ℕ} {F : Family} (hn : 1 ≤ n) (hl : n ≤ 15)
    (hf : Good F) (hb : Inside n F) : F.card ≤ n.choose 2 + (n+3)/4 := by
  by_cases hp : n ≤ 14
  · exact upper_to_14 hn hp hf hb
  have hu : 15 ≤ n := by omega
  interval_cases n
  · exact Tile.upper_15 hf hb

theorem exact_to_15 {n : ℕ} (hn : 1 ≤ n) (hl : n ≤ 15) :
    IsGreatest {k : ℕ | ∃ F, Inside n F ∧ Good F ∧ F.card = k}
      (n.choose 2 + (n+3)/4) := by
  refine ⟨szabo_lower hn,?_⟩
  rintro k ⟨F,hb,hf,rfl⟩
  exact upper_to_15 hn hl hf hb

theorem erdos_272_to_15 {n : ℕ} (hn : 1 ≤ n) (hl : n ≤ 15) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      (n.choose 2 + (n+3)/4) := by
  refine ⟨indexed_iff.mpr (realizable_iff.mpr (exact_to_15 hn hl).1),?_⟩
  exact fun _ h => (exact_to_15 hn hl).2 (realizable_iff.mp (indexed_iff.mp h))

end
end Conjectures.Erdos272


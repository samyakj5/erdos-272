module

public import Conjectures.Erdos272.TileTwentyJoined
public import Conjectures.Erdos272.Statement
public import Conjectures.Erdos272.Lower

/-! The exact maximum for 20 points with no restrictions on the sets themselves. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section

theorem exact_twenty : IsGreatest {t : ℕ | ∃ F, Inside 20 F ∧ Good F ∧ F.card = t} 195 := by
  refine ⟨?_,?_⟩
  · exact szabo_lower (n := 20) (by decide)
  rintro k ⟨F,hb,hf,rfl⟩
  exact Tile.upper_20 hf hb

theorem erdos_272_twenty :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 20) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun u => a + u*d)}
      195 := by
  refine ⟨indexed_iff.mpr (realizable_iff.mpr exact_twenty.1),?_⟩
  exact fun _ h => exact_twenty.2 (realizable_iff.mp (indexed_iff.mp h))

end
end Conjectures.Erdos272


module

public import Conjectures.Erdos272.ThreeHundred
public import Conjectures.Erdos272.Twenty
public import Conjectures.Erdos272.FiniteNineteen

@[expose] public section
namespace Conjectures.Erdos272

/-- The exact maximum on the two outer ranges. -/
theorem erdos_272_outer_20_300 : ∀ n : ℕ, 1 ≤ n → (n ≤ 20 ∨ 300 ≤ n) → IsGreatest
    {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
      (∀ i, A i ⊆ Finset.Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
        A i ∩ A j = (Finset.range k).image (fun u => a + u*d)}
    (n.choose 2 + (n+3)/4) := by
  intro n hn h
  rcases h with h | h
  · by_cases hs : n ≤ 19
    · exact erdos_272_to_19 hn hs
    have he : n = 20 := by omega
    subst n
    exact erdos_272_twenty
  · exact erdos_272_300 n h

end Conjectures.Erdos272

module
public import Conjectures.Erdos272.FiniteNineteen
public import Conjectures.Erdos272.Twenty
@[expose] public section
open Conjectures.Erdos272
theorem low_board_maximum {n : ℕ} (hn : 1 ≤ n) (hu : n ≤ 20) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Finset.Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (Finset.range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) := by
  by_cases small : n ≤ 19
  · exact erdos_272_to_19 hn small
  have eq : n = 20 := by omega
  subst n
  exact erdos_272_twenty

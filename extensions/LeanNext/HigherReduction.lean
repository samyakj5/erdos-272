module

public import LeanNext.ADQuarter
public import LeanNext.StarHundred
public import LeanNext.UpperOnly

/-!
Combining the two small-second-minimum estimates. All conclusions about
the indexed maximum below still require the stated tests at second
minimum at least four.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.HigherReduction
open Finset
open scoped Classical BigOperators

variable {n : ℕ}

theorem pairs (lo : 100 ≤ n) (hi : n ≤ 299) : MiddleBridge.PairCase n := by
  by_cases h : n ≤ 175
  · exact StarHundred.bound lo h
  exact StarUniform.pairCase (by omega) hi

theorem indexed (lo : 124 ≤ n) (hi : n ≤ 299) (larger : MiddleBridge.Larger n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  MiddleBridge.indexed (by omega) hi (pairs (by omega) hi)
    (ADQuarter.triples lo hi) larger

theorem assigned (lo : 150 ≤ n) (hi : n ≤ 299) (tests : UpperOnly.AssignedTests n) :
    IsGreatest
      {t : ℕ | ∃ A : Fin t → Finset ℕ, Function.Injective A ∧
        (∀ i, A i ⊆ Icc 1 n) ∧ ∀ i j, i ≠ j → ∃ a d k : ℕ, 0 < d ∧ 0 < k ∧
          A i ∩ A j = (range k).image (fun x => a + x*d)}
      (n.choose 2 + (n+3)/4) :=
  indexed (by omega) hi (UpperOnly.larger lo tests)

end Conjectures.Erdos272.Middle.HigherReduction

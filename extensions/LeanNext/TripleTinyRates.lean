module

public import LeanNext.TripleTinyNumbers
public import LeanNext.TripleInnerPair

/-! paper/tex/pairs.tex, Proposition prop:pairs-equal. In the cases of
one and two interior contacts, sum the losses in the first six steps.
Only the contact distances are required for the finite comparisons. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.TripleTinyRates
open Finset TripleTinyNumbers
open scoped Classical

variable {n a b : ℕ}

def tri (a : ℕ) := a*(a+1)/2

def width (a b : ℕ) := min 12 (a+b)

def missing (a b : ℕ) :=
  tri (width a b) - (tri (width a b-a) + tri (width a b-b))

def credit (a : ℕ) := if a ≤ 6 then 1 else 0
def credits (a b : ℕ) := if a ≤ 6 ∧ b ≤ 6 then 2 else 0

def single2 (n a : ℕ) := TripleInnerStep.loss n a 2 + if a = 2 then 1 else 0

def double2 (n a b : ℕ) :=
  if a = 4 ∧ b = 6 ∨ a = 6 ∧ b = 4 then 3 else TripleInnerPair.loss n a b 2

def single5 (a : ℕ) := if 5 ∣ a then 0 else 6
def double5 (a b : ℕ) := if 5 ∣ a ∨ 5 ∣ b then 0 else 6

def All (n : ℕ) : Prop :=
  ∀ a ∈ Icc 1 (n-25),
    (request n (credit a)+3 ≤ (n-6)+TripleCases.primary n a + single2 n a +
      TripleInnerStep.loss n a 3 + TripleInnerStep.loss n a 4 + single5 a +
      TripleInnerStep.loss n a 6) ∧
    ∀ b ∈ Icc 1 (n-25),
      request n (credits a b)+3 ≤ 2*(n-6)+missing a b + double2 n a b +
        TripleInnerPair.loss n a b 3 + TripleInnerPair.loss n a b 4 +
        double5 a b + TripleInnerPair.loss n a b 6

instance (n : ℕ) : Decidable (All n) := by
  unfold All
  infer_instance

section
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

private theorem ok52 : All 52 := by decide +kernel
private theorem ok53 : All 53 := by decide +kernel
private theorem ok54 : All 54 := by decide +kernel
private theorem ok55 : All 55 := by decide +kernel
private theorem ok56 : All 56 := by decide +kernel
private theorem ok57 : All 57 := by decide +kernel

end

theorem book (hn : 52 ≤ n) (hu : n ≤ 57) : All n := by
  have values : n = 52 ∨ n = 53 ∨ n = 54 ∨ n = 55 ∨ n = 56 ∨ n = 57 := by omega
  rcases values with rfl|rfl|rfl|rfl|rfl|rfl
  · exact ok52
  · exact ok53
  · exact ok54
  · exact ok55
  · exact ok56
  exact ok57

end Conjectures.Erdos272.Middle.TripleTinyRates

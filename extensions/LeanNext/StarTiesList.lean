module

public import LeanNext.StarExtraPivot

/-! The three empty-blocker referrals at the true-reach boundary. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.StarTies

variable {n m g A P : ℕ} {L : List ℕ}

def casesAt (n m g A P : ℕ) : Prop :=
  A = 2 ∧ P = 7 ∧ ((n = 22 ∧ m = 9 ∧ g = 6) ∨
    (n = 23 ∧ m = 11 ∧ (g = 6 ∨ g = 10)))

instance (n m g A P : ℕ) : Decidable (casesAt n m g A P) := by
  unfold casesAt
  infer_instance

def Special (n m g A P : ℕ) (B : Finset ℕ) : Prop :=
  B = ∅ ∧ casesAt n m g A P

def selected (n m g A P : ℕ) (L : List ℕ) : Bool :=
  decide (L = [] ∧ casesAt n m g A P)

theorem closed (ok : selected n m g A P L = true) : Special n m g A P L.toFinset := by
  obtain ⟨rfl,yes⟩ : L = [] ∧ casesAt n m g A P := of_decide_eq_true ok
  exact ⟨rfl,yes⟩

end Conjectures.Erdos272.Middle.StarTies

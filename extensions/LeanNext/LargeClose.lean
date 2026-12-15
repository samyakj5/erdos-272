module

public import LeanNext.LargeHeight

/-!
Section lg:one in paper/tex/large.tex. An exceptional label on the
core's grid, near enough to enter a run with two core positions
from a segment of length h−1. The gap is measured from the core end.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeClose
open Finset
open scoped Classical
noncomputable section

def Near (h : ℕ) (X : Block) : Prop :=
  ∃ (P : Block) (y : ℤ) (d g : ℕ), X = insert y P ∧ y ∉ P ∧
    Line P d ∧ h-1 ≤ P.card ∧ 2 ≤ g ∧ g ≤ h-2 ∧
    (lo P = y + (g:ℤ)*d ∨ hi P = y - (g:ℤ)*d)

end
end Conjectures.Erdos272.Middle.LargeClose

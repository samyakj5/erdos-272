module

public import LeanNext.LargeClose

/-!
Section lg:one in paper/tex/large.tex. Filter the on-grid labels by a
gap threshold r measured from the end of the core.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.LargeHeightGap
open Finset
open scoped Classical
noncomputable section

def Close (h r : ℕ) (X : Block) : Prop :=
  ∃ (P : Block) (y : ℤ) (d g : ℕ), X = insert y P ∧ y ∉ P ∧
    Line P d ∧ h-1 ≤ P.card ∧ 2 ≤ g ∧ g ≤ r ∧
    (lo P = y + (g:ℤ)*d ∨ hi P = y - (g:ℤ)*d)

end
end Conjectures.Erdos272.Middle.LargeHeightGap

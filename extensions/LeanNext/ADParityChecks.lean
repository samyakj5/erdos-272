module

public import LeanNext.ADParityFees
public import LeanNext.ADShortParity
public import LeanNext.ADCommonEntries

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
For each exceptional pattern verify the two short-cell estimates on
widths 23 and 18. These are the widths at steps four and five when
n = 94. The separate ADCommonData proof certifies the chart entries. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADParityChecks
open ADCommonData (chart32)
noncomputable section

def Checks (D : ADNarrow.Chart) : Prop :=
  ∀ {h g k : ℕ}, special h g k →
    ADShortParity.check D 23 h (white g k 4) (four h) = true ∧
    ADShortParity.check D 18 h (white g k 5) (five h) = true

set_option maxRecDepth 8000 in
set_option maxHeartbeats 20000000 in
theorem checked {h g k : ℕ} (s : special h g k) :
    ADShortParity.check chart32 23 h (white g k 4) (four h) = true ∧
    ADShortParity.check chart32 18 h (white g k 5) (five h) = true := by
  rcases s with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl|rfl|rfl⟩ |
    ⟨rfl,rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel

theorem all_checked : Checks chart32 := by
  intro h g k s
  exact checked s

end
end Conjectures.Erdos272.Middle.ADParityChecks

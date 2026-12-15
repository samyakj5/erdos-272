module

public import LeanNext.ADTerminal94
public import LeanNext.ADTerminal95
public import LeanNext.ADTerminal96
public import LeanNext.ADTerminal97
public import LeanNext.ADTerminal98
public import LeanNext.ADTerminal99

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-budget.
Join the six board scans and all ten refined prices. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADTerminalNumbers
open ADCommonData (chart32 chart49)

theorem passed : ADTerminal.Passed (ADSchedule.amount chart49 chart32 6540) := by
  refine ⟨?_,?_⟩
  swap
  · intro h g k s
    exact last s
  intro n h hn hu hm top
  have choices : n = 94 ∨ n = 95 ∨ n = 96 ∨ n = 97 ∨ n = 98 ∨ n = 99 := by omega
  rcases choices with rfl|rfl|rfl|rfl|rfl|rfl
  · exact rows94 hm top
  · exact rows95 hm top
  · exact rows96 hm top
  · exact rows97 hm top
  · exact rows98 hm top
  exact rows99 hm top

end Conjectures.Erdos272.Middle.ADTerminalNumbers

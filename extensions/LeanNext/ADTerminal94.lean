module

public import LeanNext.ADTerminal
public import LeanNext.ADCommonEntries
public import LeanNext.ADSchedule

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-budget.
Check all heights on this board by exact arithmetic. These tests only
use the candidate prices. Their geometric certificates are supplied
to the final theorem separately. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADTerminalNumbers
open ADTerminal (band band_ok row remaining)
open ADCommonData (chart32 chart49)
noncomputable section

section
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

private theorem line94_6 : band (ADSchedule.amount chart49 chart32 6540) 94 6 1 = true :=
  by decide +kernel

private theorem line94_7 : band (ADSchedule.amount chart49 chart32 6540) 94 7 1 = true :=
  by decide +kernel

private theorem line94_8 : band (ADSchedule.amount chart49 chart32 6540) 94 8 1 = true :=
  by decide +kernel

private theorem line94_9 : band (ADSchedule.amount chart49 chart32 6540) 94 9 1 = true :=
  by decide +kernel

private theorem line94_10 : band (ADSchedule.amount chart49 chart32 6540) 94 10 1 = true :=
  by decide +kernel

private theorem line94_11 : band (ADSchedule.amount chart49 chart32 6540) 94 11 3 = true :=
  by decide +kernel

private theorem line94_14 : band (ADSchedule.amount chart49 chart32 6540) 94 14 4 = true :=
  by decide +kernel

private theorem line94_18 : band (ADSchedule.amount chart49 chart32 6540) 94 18 6 = true :=
  by decide +kernel

private theorem line94_24 : band (ADSchedule.amount chart49 chart32 6540) 94 24 10 = true :=
  by decide +kernel

private theorem line94_34 : band (ADSchedule.amount chart49 chart32 6540) 94 34 15 = true :=
  by decide +kernel

theorem last {h g k : ℕ} (s : ADParityChecks.special h g k) :
    remaining (ADSchedule.amount chart49 chart32 6540) h g k = true := by
  rcases s with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl|rfl|rfl⟩ |
    ⟨rfl,rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl,rfl|rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> decide +kernel

end

theorem rows94 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+94/2) :
    row (ADSchedule.amount chart49 chart32 6540) 94 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line94_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line94_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line94_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line94_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line94_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line94_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line94_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line94_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line94_24 (by omega) (by omega)
  exact band_ok line94_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADTerminalNumbers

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

private theorem line96_6 : band (ADSchedule.amount chart49 chart32 6540) 96 6 1 = true :=
  by decide +kernel

private theorem line96_7 : band (ADSchedule.amount chart49 chart32 6540) 96 7 1 = true :=
  by decide +kernel

private theorem line96_8 : band (ADSchedule.amount chart49 chart32 6540) 96 8 1 = true :=
  by decide +kernel

private theorem line96_9 : band (ADSchedule.amount chart49 chart32 6540) 96 9 1 = true :=
  by decide +kernel

private theorem line96_10 : band (ADSchedule.amount chart49 chart32 6540) 96 10 1 = true :=
  by decide +kernel

private theorem line96_11 : band (ADSchedule.amount chart49 chart32 6540) 96 11 3 = true :=
  by decide +kernel

private theorem line96_14 : band (ADSchedule.amount chart49 chart32 6540) 96 14 4 = true :=
  by decide +kernel

private theorem line96_18 : band (ADSchedule.amount chart49 chart32 6540) 96 18 6 = true :=
  by decide +kernel

private theorem line96_24 : band (ADSchedule.amount chart49 chart32 6540) 96 24 10 = true :=
  by decide +kernel

private theorem line96_34 : band (ADSchedule.amount chart49 chart32 6540) 96 34 16 = true :=
  by decide +kernel

end

theorem rows96 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+96/2) :
    row (ADSchedule.amount chart49 chart32 6540) 96 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line96_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line96_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line96_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line96_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line96_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line96_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line96_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line96_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line96_24 (by omega) (by omega)
  exact band_ok line96_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADTerminalNumbers

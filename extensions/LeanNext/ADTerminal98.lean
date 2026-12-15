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

private theorem line98_6 : band (ADSchedule.amount chart49 chart32 6540) 98 6 1 = true :=
  by decide +kernel

private theorem line98_7 : band (ADSchedule.amount chart49 chart32 6540) 98 7 1 = true :=
  by decide +kernel

private theorem line98_8 : band (ADSchedule.amount chart49 chart32 6540) 98 8 1 = true :=
  by decide +kernel

private theorem line98_9 : band (ADSchedule.amount chart49 chart32 6540) 98 9 1 = true :=
  by decide +kernel

private theorem line98_10 : band (ADSchedule.amount chart49 chart32 6540) 98 10 1 = true :=
  by decide +kernel

private theorem line98_11 : band (ADSchedule.amount chart49 chart32 6540) 98 11 3 = true :=
  by decide +kernel

private theorem line98_14 : band (ADSchedule.amount chart49 chart32 6540) 98 14 4 = true :=
  by decide +kernel

private theorem line98_18 : band (ADSchedule.amount chart49 chart32 6540) 98 18 6 = true :=
  by decide +kernel

private theorem line98_24 : band (ADSchedule.amount chart49 chart32 6540) 98 24 10 = true :=
  by decide +kernel

private theorem line98_34 : band (ADSchedule.amount chart49 chart32 6540) 98 34 17 = true :=
  by decide +kernel

end

theorem rows98 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+98/2) :
    row (ADSchedule.amount chart49 chart32 6540) 98 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line98_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line98_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line98_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line98_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line98_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line98_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line98_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line98_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line98_24 (by omega) (by omega)
  exact band_ok line98_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADTerminalNumbers

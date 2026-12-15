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

private theorem line95_6 : band (ADSchedule.amount chart49 chart32 6540) 95 6 1 = true :=
  by decide +kernel

private theorem line95_7 : band (ADSchedule.amount chart49 chart32 6540) 95 7 1 = true :=
  by decide +kernel

private theorem line95_8 : band (ADSchedule.amount chart49 chart32 6540) 95 8 1 = true :=
  by decide +kernel

private theorem line95_9 : band (ADSchedule.amount chart49 chart32 6540) 95 9 1 = true :=
  by decide +kernel

private theorem line95_10 : band (ADSchedule.amount chart49 chart32 6540) 95 10 1 = true :=
  by decide +kernel

private theorem line95_11 : band (ADSchedule.amount chart49 chart32 6540) 95 11 3 = true :=
  by decide +kernel

private theorem line95_14 : band (ADSchedule.amount chart49 chart32 6540) 95 14 4 = true :=
  by decide +kernel

private theorem line95_18 : band (ADSchedule.amount chart49 chart32 6540) 95 18 6 = true :=
  by decide +kernel

private theorem line95_24 : band (ADSchedule.amount chart49 chart32 6540) 95 24 10 = true :=
  by decide +kernel

private theorem line95_34 : band (ADSchedule.amount chart49 chart32 6540) 95 34 15 = true :=
  by decide +kernel

end

theorem rows95 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+95/2) :
    row (ADSchedule.amount chart49 chart32 6540) 95 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line95_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line95_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line95_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line95_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line95_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line95_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line95_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line95_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line95_24 (by omega) (by omega)
  exact band_ok line95_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADTerminalNumbers

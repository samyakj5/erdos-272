module

public import LeanNext.ADJointConcrete
public import LeanNext.ADJointData

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-budget.
Check all heights on this board by exact arithmetic. These tests only
use the candidate prices. Their geometric certificates are supplied
to the final theorem separately. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointNumbers
open ADJointConcrete (band band_ok)
open ADJointTree (row)
open ADJointData (amount)
noncomputable section

section
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

private theorem line91_6 : band amount 6340 91 6 1 = true :=
  by decide +kernel

private theorem line91_7 : band amount 6340 91 7 1 = true :=
  by decide +kernel

private theorem line91_8 : band amount 6340 91 8 1 = true :=
  by decide +kernel

private theorem line91_9 : band amount 6340 91 9 1 = true :=
  by decide +kernel

private theorem line91_10 : band amount 6340 91 10 1 = true :=
  by decide +kernel

private theorem line91_11 : band amount 6340 91 11 3 = true :=
  by decide +kernel

private theorem line91_14 : band amount 6340 91 14 4 = true :=
  by decide +kernel

private theorem line91_18 : band amount 6340 91 18 6 = true :=
  by decide +kernel

private theorem line91_24 : band amount 6340 91 24 10 = true :=
  by decide +kernel

private theorem line91_34 : band amount 6340 91 34 13 = true :=
  by decide +kernel

end

theorem rows91 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+91/2) :
    row amount 6340 91 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line91_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line91_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line91_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line91_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line91_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line91_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line91_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line91_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line91_24 (by omega) (by omega)
  exact band_ok line91_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointNumbers

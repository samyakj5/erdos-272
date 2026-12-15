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

private theorem line92_6 : band amount 6340 92 6 1 = true :=
  by decide +kernel

private theorem line92_7 : band amount 6340 92 7 1 = true :=
  by decide +kernel

private theorem line92_8 : band amount 6340 92 8 1 = true :=
  by decide +kernel

private theorem line92_9 : band amount 6340 92 9 1 = true :=
  by decide +kernel

private theorem line92_10 : band amount 6340 92 10 1 = true :=
  by decide +kernel

private theorem line92_11 : band amount 6340 92 11 3 = true :=
  by decide +kernel

private theorem line92_14 : band amount 6340 92 14 4 = true :=
  by decide +kernel

private theorem line92_18 : band amount 6340 92 18 6 = true :=
  by decide +kernel

private theorem line92_24 : band amount 6340 92 24 10 = true :=
  by decide +kernel

private theorem line92_34 : band amount 6340 92 34 14 = true :=
  by decide +kernel

end

theorem rows92 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+92/2) :
    row amount 6340 92 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line92_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line92_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line92_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line92_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line92_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line92_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line92_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line92_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line92_24 (by omega) (by omega)
  exact band_ok line92_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointNumbers

module

public import LeanNext.ADJointLower

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-budget.
Check all heights on this board by exact arithmetic. These tests only
use the candidate prices. Their geometric certificates are supplied
to the final theorem separately. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointNumbers
open ADJointLower (band band_ok row)
noncomputable section

section
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

private theorem line89_6 : band 89 6 1 = true :=
  by decide +kernel

private theorem line89_7 : band 89 7 1 = true :=
  by decide +kernel

private theorem line89_8 : band 89 8 1 = true :=
  by decide +kernel

private theorem line89_9 : band 89 9 1 = true :=
  by decide +kernel

private theorem line89_10 : band 89 10 1 = true :=
  by decide +kernel

private theorem line89_11 : band 89 11 3 = true :=
  by decide +kernel

private theorem line89_14 : band 89 14 4 = true :=
  by decide +kernel

private theorem line89_18 : band 89 18 6 = true :=
  by decide +kernel

private theorem line89_24 : band 89 24 10 = true :=
  by decide +kernel

private theorem line89_34 : band 89 34 12 = true :=
  by decide +kernel

end

theorem rows89 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+89/2) :
    row 89 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line89_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line89_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line89_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line89_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line89_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line89_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line89_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line89_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line89_24 (by omega) (by omega)
  exact band_ok line89_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointNumbers

module

public import LeanNext.ADJointNarrow

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-budget.
Check all heights on this board by exact arithmetic. These tests only
use the candidate prices. Their geometric certificates are supplied
to the final theorem separately. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointNumbers
open ADJointNarrow (band band_ok row)
noncomputable section

section
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

private theorem line84_6 : band 84 6 1 = true :=
  by decide +kernel

private theorem line84_7 : band 84 7 1 = true :=
  by decide +kernel

private theorem line84_8 : band 84 8 1 = true :=
  by decide +kernel

private theorem line84_9 : band 84 9 1 = true :=
  by decide +kernel

private theorem line84_10 : band 84 10 1 = true :=
  by decide +kernel

private theorem line84_11 : band 84 11 3 = true :=
  by decide +kernel

private theorem line84_14 : band 84 14 4 = true :=
  by decide +kernel

private theorem line84_18 : band 84 18 6 = true :=
  by decide +kernel

private theorem line84_24 : band 84 24 10 = true :=
  by decide +kernel

private theorem line84_34 : band 84 34 10 = true :=
  by decide +kernel

end

theorem rows84 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+84/2) :
    row 84 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line84_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line84_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line84_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line84_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line84_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line84_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line84_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line84_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line84_24 (by omega) (by omega)
  exact band_ok line84_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointNumbers

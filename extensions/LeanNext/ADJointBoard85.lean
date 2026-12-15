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

private theorem line85_6 : band 85 6 1 = true :=
  by decide +kernel

private theorem line85_7 : band 85 7 1 = true :=
  by decide +kernel

private theorem line85_8 : band 85 8 1 = true :=
  by decide +kernel

private theorem line85_9 : band 85 9 1 = true :=
  by decide +kernel

private theorem line85_10 : band 85 10 1 = true :=
  by decide +kernel

private theorem line85_11 : band 85 11 3 = true :=
  by decide +kernel

private theorem line85_14 : band 85 14 4 = true :=
  by decide +kernel

private theorem line85_18 : band 85 18 6 = true :=
  by decide +kernel

private theorem line85_24 : band 85 24 10 = true :=
  by decide +kernel

private theorem line85_34 : band 85 34 10 = true :=
  by decide +kernel

end

theorem rows85 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+85/2) :
    row 85 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line85_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line85_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line85_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line85_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line85_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line85_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line85_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line85_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line85_24 (by omega) (by omega)
  exact band_ok line85_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointNumbers

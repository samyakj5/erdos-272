module

public import LeanNext.ADJointFlexible

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-budget.
Check all heights on this board by exact arithmetic. These tests only
use the candidate prices. Their geometric certificates are supplied
to the final theorem separately. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointNumbers
open ADJointFlexible (band band_ok row)
noncomputable section

section
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

private theorem line86_6 : band 86 6 1 = true :=
  by decide +kernel

private theorem line86_7 : band 86 7 1 = true :=
  by decide +kernel

private theorem line86_8 : band 86 8 1 = true :=
  by decide +kernel

private theorem line86_9 : band 86 9 1 = true :=
  by decide +kernel

private theorem line86_10 : band 86 10 1 = true :=
  by decide +kernel

private theorem line86_11 : band 86 11 3 = true :=
  by decide +kernel

private theorem line86_14 : band 86 14 4 = true :=
  by decide +kernel

private theorem line86_18 : band 86 18 6 = true :=
  by decide +kernel

private theorem line86_24 : band 86 24 10 = true :=
  by decide +kernel

private theorem line86_34 : band 86 34 11 = true :=
  by decide +kernel

end

theorem rows86 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+86/2) :
    row 86 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line86_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line86_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line86_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line86_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line86_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line86_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line86_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line86_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line86_24 (by omega) (by omega)
  exact band_ok line86_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointNumbers

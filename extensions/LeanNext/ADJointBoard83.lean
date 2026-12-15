module

public import LeanNext.ADJointMarkRates

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-budget.
Check all heights on this board by exact arithmetic. These tests only
use the candidate prices. Their geometric certificates are supplied
to the final theorem separately. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointNumbers
open ADJointMarkRates (saving charge)
open ADJointData (amount)
open StarIntervalTable (scan scan_block)
noncomputable section

def row83 (n h : ℕ) :=
  if 14 ≤ h ∧ h ≤ 26 then ADJointEmpty.row amount (charge n h (saving h)) n h (n-saving h)
  else ADJointShift.row amount (charge n h (saving h)) n h (n-saving h)

private def band (n low len : ℕ) := scan (fun j => row83 n (low+j)) len

private theorem band_ok {n h low len : ℕ} (ok : band n low len = true)
    (hl : low ≤ h) (hu : h < low+len) : row83 n h = true :=
  scan_block (f := row83 n) ok hl hu

section
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

private theorem line83_6 : band 83 6 1 = true :=
  by decide +kernel

private theorem line83_7 : band 83 7 1 = true :=
  by decide +kernel

private theorem line83_8 : band 83 8 1 = true :=
  by decide +kernel

private theorem line83_9 : band 83 9 1 = true :=
  by decide +kernel

private theorem line83_10 : band 83 10 1 = true :=
  by decide +kernel

private theorem line83_11 : band 83 11 3 = true :=
  by decide +kernel

private theorem line83_14 : band 83 14 4 = true :=
  by decide +kernel

private theorem line83_18 : band 83 18 6 = true :=
  by decide +kernel

private theorem line83_24 : band 83 24 10 = true :=
  by decide +kernel

private theorem line83_34 : band 83 34 9 = true :=
  by decide +kernel

end

theorem rows83 {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 1+83/2) :
    row83 83 h = true := by
  by_cases small0 : h < 7
  · exact band_ok line83_6 (by omega) (by omega)
  by_cases small1 : h < 8
  · exact band_ok line83_7 (by omega) (by omega)
  by_cases small2 : h < 9
  · exact band_ok line83_8 (by omega) (by omega)
  by_cases small3 : h < 10
  · exact band_ok line83_9 (by omega) (by omega)
  by_cases small4 : h < 11
  · exact band_ok line83_10 (by omega) (by omega)
  by_cases small5 : h < 14
  · exact band_ok line83_11 (by omega) (by omega)
  by_cases small6 : h < 18
  · exact band_ok line83_14 (by omega) (by omega)
  by_cases small7 : h < 24
  · exact band_ok line83_18 (by omega) (by omega)
  by_cases small8 : h < 34
  · exact band_ok line83_24 (by omega) (by omega)
  exact band_ok line83_34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointNumbers

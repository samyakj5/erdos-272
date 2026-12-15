module

public import LeanNext.ADJointPairTree

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-budget.
At 82 points the mask retains the sharper charge on step two. Height
25 uses a separate direct argument and is omitted from this scan. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointBoard82
open StarIntervalTable (scan scan_block)
noncomputable section

def saving (h : ℕ) :=
  if 19 ≤ h then h-(24-h) else if 18 ≤ h then 13 else if 17 ≤ h then 12 else
  if 16 ≤ h then 10 else if 15 ≤ h then 9 else if 13 ≤ h then 8 else
  if 10 ≤ h then 7 else 5

def baseFee (h : ℕ) :=
  if 8 ≤ h ∧ h ≤ 10 then 2950 else
  if 11 ≤ h ∧ h ≤ 16 then 3200 else 3440

def target (h a : ℕ) :=
  max (baseFee h+115*(13+a-h-8)) (6340-115*(36-a))

def charge (h a : ℕ) := if 25 ≤ h then 5660 else target h a

def row (h : ℕ) := ADJointPairTree.row (charge h (saving h)) h (82-saving h)
def band (low len : ℕ) := scan (fun j => row (low+j)) len

private theorem band_ok {h low len : ℕ} (ok : band low len = true)
    (hl : low ≤ h) (hu : h < low+len) : row h = true :=
  scan_block (f := row) ok hl hu

section
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

private theorem line6 : band 6 1 = true := by decide +kernel
private theorem line7 : band 7 1 = true := by decide +kernel
private theorem line8 : band 8 1 = true := by decide +kernel
private theorem line9 : band 9 1 = true := by decide +kernel
private theorem line10 : band 10 1 = true := by decide +kernel
private theorem line11 : band 11 2 = true := by decide +kernel
private theorem line13 : band 13 2 = true := by decide +kernel
private theorem line15 : band 15 3 = true := by decide +kernel
private theorem line18 : band 18 7 = true := by decide +kernel
private theorem line26 : band 26 8 = true := by decide +kernel
private theorem line34 : band 34 9 = true := by decide +kernel

end

theorem checked {h : ℕ} (lo : 6 ≤ h) (top : h ≤ 42) (other : h ≠ 25) :
    row h = true := by
  by_cases small6 : h < 7
  · exact band_ok line6 (by omega) (by omega)
  by_cases small7 : h < 8
  · exact band_ok line7 (by omega) (by omega)
  by_cases small8 : h < 9
  · exact band_ok line8 (by omega) (by omega)
  by_cases small9 : h < 10
  · exact band_ok line9 (by omega) (by omega)
  by_cases small10 : h < 11
  · exact band_ok line10 (by omega) (by omega)
  by_cases small11 : h < 13
  · exact band_ok line11 (by omega) (by omega)
  by_cases small13 : h < 15
  · exact band_ok line13 (by omega) (by omega)
  by_cases small15 : h < 18
  · exact band_ok line15 (by omega) (by omega)
  by_cases small18 : h < 25
  · exact band_ok line18 (by omega) (by omega)
  by_cases small26 : h < 34
  · exact band_ok line26 (by omega) (by omega)
  exact band_ok line34 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointBoard82

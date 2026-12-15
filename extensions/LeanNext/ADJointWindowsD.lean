module

public import LeanNext.ADJointData

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Verify the exact positions for widths 41 through 43. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

namespace Conjectures.Erdos272.Middle.ADJointData
open ADCommonData (chart49)
open ADJointScan (block stripe block_ok)
noncomputable section

private theorem w41z0 : block chart49 amount 41 0 5 = true := by decide +kernel
private theorem w41z5 : block chart49 amount 41 5 8 = true := by decide +kernel
private theorem w41z13 : block chart49 amount 41 13 28 = true := by decide +kernel

theorem paid41 {z : ℕ} (hz : z < 41) : stripe chart49 amount 41 z = true := by
  by_cases next0 : z < 5
  · exact block_ok w41z0 (by omega) (by omega)
  by_cases next1 : z < 13
  · exact block_ok w41z5 (by omega) (by omega)
  exact block_ok w41z13 (by omega) (by omega)

private theorem w42z0 : block chart49 amount 42 0 5 = true := by decide +kernel
private theorem w42z5 : block chart49 amount 42 5 7 = true := by decide +kernel
private theorem w42z12 : block chart49 amount 42 12 16 = true := by decide +kernel
private theorem w42z28 : block chart49 amount 42 28 14 = true := by decide +kernel

theorem paid42 {z : ℕ} (hz : z < 42) : stripe chart49 amount 42 z = true := by
  by_cases next0 : z < 5
  · exact block_ok w42z0 (by omega) (by omega)
  by_cases next1 : z < 12
  · exact block_ok w42z5 (by omega) (by omega)
  by_cases next2 : z < 28
  · exact block_ok w42z12 (by omega) (by omega)
  exact block_ok w42z28 (by omega) (by omega)

private theorem w43z0 : block chart49 amount 43 0 5 = true := by decide +kernel
private theorem w43z5 : block chart49 amount 43 5 7 = true := by decide +kernel
private theorem w43z12 : block chart49 amount 43 12 14 = true := by decide +kernel
private theorem w43z26 : block chart49 amount 43 26 17 = true := by decide +kernel

theorem paid43 {z : ℕ} (hz : z < 43) : stripe chart49 amount 43 z = true := by
  by_cases next0 : z < 5
  · exact block_ok w43z0 (by omega) (by omega)
  by_cases next1 : z < 12
  · exact block_ok w43z5 (by omega) (by omega)
  by_cases next2 : z < 26
  · exact block_ok w43z12 (by omega) (by omega)
  exact block_ok w43z26 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointData

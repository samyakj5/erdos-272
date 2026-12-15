module

public import LeanNext.ADJointData

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Verify the exact positions for widths 44 through 46. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

namespace Conjectures.Erdos272.Middle.ADJointData
open ADCommonData (chart49)
open ADJointScan (block stripe block_ok)
noncomputable section

private theorem w44z0 : block chart49 amount 44 0 4 = true := by decide +kernel
private theorem w44z4 : block chart49 amount 44 4 6 = true := by decide +kernel
private theorem w44z10 : block chart49 amount 44 10 9 = true := by decide +kernel
private theorem w44z19 : block chart49 amount 44 19 25 = true := by decide +kernel

theorem paid44 {z : ℕ} (hz : z < 44) : stripe chart49 amount 44 z = true := by
  by_cases next0 : z < 4
  · exact block_ok w44z0 (by omega) (by omega)
  by_cases next1 : z < 10
  · exact block_ok w44z4 (by omega) (by omega)
  by_cases next2 : z < 19
  · exact block_ok w44z10 (by omega) (by omega)
  exact block_ok w44z19 (by omega) (by omega)

private theorem w45z0 : block chart49 amount 45 0 4 = true := by decide +kernel
private theorem w45z4 : block chart49 amount 45 4 5 = true := by decide +kernel
private theorem w45z9 : block chart49 amount 45 9 8 = true := by decide +kernel
private theorem w45z17 : block chart49 amount 45 17 28 = true := by decide +kernel

theorem paid45 {z : ℕ} (hz : z < 45) : stripe chart49 amount 45 z = true := by
  by_cases next0 : z < 4
  · exact block_ok w45z0 (by omega) (by omega)
  by_cases next1 : z < 9
  · exact block_ok w45z4 (by omega) (by omega)
  by_cases next2 : z < 17
  · exact block_ok w45z9 (by omega) (by omega)
  exact block_ok w45z17 (by omega) (by omega)

private theorem w46z1 : block chart49 amount 46 1 4 = true := by decide +kernel
private theorem w46z5 : block chart49 amount 46 5 5 = true := by decide +kernel
private theorem w46z10 : block chart49 amount 46 10 8 = true := by decide +kernel
private theorem w46z18 : block chart49 amount 46 18 28 = true := by decide +kernel

theorem paid46 {z : ℕ} (hz : z < 46) : stripe chart49 amount 46 z = true := by
  by_cases next0 : z < 1
  · exact block_ok low46 (by omega) (by omega)
  by_cases next1 : z < 5
  · exact block_ok w46z1 (by omega) (by omega)
  by_cases next2 : z < 10
  · exact block_ok w46z5 (by omega) (by omega)
  by_cases next3 : z < 18
  · exact block_ok w46z10 (by omega) (by omega)
  exact block_ok w46z18 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointData

module

public import LeanNext.ADJointData

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Verify the exact positions for widths 36 through 40. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

namespace Conjectures.Erdos272.Middle.ADJointData
open ADCommonData (chart49)
open ADJointScan (block stripe block_ok)
noncomputable section

private theorem w36z0 : block chart49 amount 36 0 8 = true := by decide +kernel
private theorem w36z8 : block chart49 amount 36 8 28 = true := by decide +kernel

theorem paid36 {z : ℕ} (hz : z < 36) : stripe chart49 amount 36 z = true := by
  by_cases next0 : z < 8
  · exact block_ok w36z0 (by omega) (by omega)
  exact block_ok w36z8 (by omega) (by omega)

private theorem w37z0 : block chart49 amount 37 0 7 = true := by decide +kernel
private theorem w37z7 : block chart49 amount 37 7 16 = true := by decide +kernel
private theorem w37z23 : block chart49 amount 37 23 14 = true := by decide +kernel

theorem paid37 {z : ℕ} (hz : z < 37) : stripe chart49 amount 37 z = true := by
  by_cases next0 : z < 7
  · exact block_ok w37z0 (by omega) (by omega)
  by_cases next1 : z < 23
  · exact block_ok w37z7 (by omega) (by omega)
  exact block_ok w37z23 (by omega) (by omega)

private theorem w38z0 : block chart49 amount 38 0 7 = true := by decide +kernel
private theorem w38z7 : block chart49 amount 38 7 14 = true := by decide +kernel
private theorem w38z21 : block chart49 amount 38 21 17 = true := by decide +kernel

theorem paid38 {z : ℕ} (hz : z < 38) : stripe chart49 amount 38 z = true := by
  by_cases next0 : z < 7
  · exact block_ok w38z0 (by omega) (by omega)
  by_cases next1 : z < 21
  · exact block_ok w38z7 (by omega) (by omega)
  exact block_ok w38z21 (by omega) (by omega)

private theorem w39z0 : block chart49 amount 39 0 6 = true := by decide +kernel
private theorem w39z6 : block chart49 amount 39 6 10 = true := by decide +kernel
private theorem w39z16 : block chart49 amount 39 16 23 = true := by decide +kernel

theorem paid39 {z : ℕ} (hz : z < 39) : stripe chart49 amount 39 z = true := by
  by_cases next0 : z < 6
  · exact block_ok w39z0 (by omega) (by omega)
  by_cases next1 : z < 16
  · exact block_ok w39z6 (by omega) (by omega)
  exact block_ok w39z16 (by omega) (by omega)

private theorem w40z0 : block chart49 amount 40 0 6 = true := by decide +kernel
private theorem w40z6 : block chart49 amount 40 6 9 = true := by decide +kernel
private theorem w40z15 : block chart49 amount 40 15 25 = true := by decide +kernel

theorem paid40 {z : ℕ} (hz : z < 40) : stripe chart49 amount 40 z = true := by
  by_cases next0 : z < 6
  · exact block_ok w40z0 (by omega) (by omega)
  by_cases next1 : z < 15
  · exact block_ok w40z6 (by omega) (by omega)
  exact block_ok w40z15 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointData

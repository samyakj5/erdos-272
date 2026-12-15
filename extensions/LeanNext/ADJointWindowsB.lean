module

public import LeanNext.ADJointData

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Verify the exact positions for widths 29 through 35. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

namespace Conjectures.Erdos272.Middle.ADJointData
open ADCommonData (chart49)
open ADJointScan (block stripe block_ok)
noncomputable section

private theorem w29z0 : block chart49 amount 29 0 29 = true := by decide +kernel

theorem paid29 {z : ℕ} (hz : z < 29) : stripe chart49 amount 29 z = true := by
  exact block_ok w29z0 (by omega) (by omega)

private theorem w30z0 : block chart49 amount 30 0 16 = true := by decide +kernel
private theorem w30z16 : block chart49 amount 30 16 14 = true := by decide +kernel

theorem paid30 {z : ℕ} (hz : z < 30) : stripe chart49 amount 30 z = true := by
  by_cases next0 : z < 16
  · exact block_ok w30z0 (by omega) (by omega)
  exact block_ok w30z16 (by omega) (by omega)

private theorem w31z0 : block chart49 amount 31 0 14 = true := by decide +kernel
private theorem w31z14 : block chart49 amount 31 14 17 = true := by decide +kernel

theorem paid31 {z : ℕ} (hz : z < 31) : stripe chart49 amount 31 z = true := by
  by_cases next0 : z < 14
  · exact block_ok w31z0 (by omega) (by omega)
  exact block_ok w31z14 (by omega) (by omega)

private theorem w32z0 : block chart49 amount 32 0 12 = true := by decide +kernel
private theorem w32z12 : block chart49 amount 32 12 20 = true := by decide +kernel

theorem paid32 {z : ℕ} (hz : z < 32) : stripe chart49 amount 32 z = true := by
  by_cases next0 : z < 12
  · exact block_ok w32z0 (by omega) (by omega)
  exact block_ok w32z12 (by omega) (by omega)

private theorem w33z0 : block chart49 amount 33 0 10 = true := by decide +kernel
private theorem w33z10 : block chart49 amount 33 10 23 = true := by decide +kernel

theorem paid33 {z : ℕ} (hz : z < 33) : stripe chart49 amount 33 z = true := by
  by_cases next0 : z < 10
  · exact block_ok w33z0 (by omega) (by omega)
  exact block_ok w33z10 (by omega) (by omega)

private theorem w34z0 : block chart49 amount 34 0 9 = true := by decide +kernel
private theorem w34z9 : block chart49 amount 34 9 25 = true := by decide +kernel

theorem paid34 {z : ℕ} (hz : z < 34) : stripe chart49 amount 34 z = true := by
  by_cases next0 : z < 9
  · exact block_ok w34z0 (by omega) (by omega)
  exact block_ok w34z9 (by omega) (by omega)

private theorem w35z0 : block chart49 amount 35 0 9 = true := by decide +kernel
private theorem w35z9 : block chart49 amount 35 9 26 = true := by decide +kernel

theorem paid35 {z : ℕ} (hz : z < 35) : stripe chart49 amount 35 z = true := by
  by_cases next0 : z < 9
  · exact block_ok w35z0 (by omega) (by omega)
  exact block_ok w35z9 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointData

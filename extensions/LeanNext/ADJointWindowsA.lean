module

public import LeanNext.ADJointData

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Verify the exact positions for widths 6 through 28. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 24000
set_option maxHeartbeats 22000000

namespace Conjectures.Erdos272.Middle.ADJointData
open ADCommonData (chart49)
open ADJointScan (block stripe block_ok)
noncomputable section

private theorem w6z0 : block chart49 amount 6 0 6 = true := by decide +kernel

theorem paid6 {z : ℕ} (hz : z < 6) : stripe chart49 amount 6 z = true := by
  exact block_ok w6z0 (by omega) (by omega)

private theorem w7z0 : block chart49 amount 7 0 7 = true := by decide +kernel

theorem paid7 {z : ℕ} (hz : z < 7) : stripe chart49 amount 7 z = true := by
  exact block_ok w7z0 (by omega) (by omega)

private theorem w8z0 : block chart49 amount 8 0 8 = true := by decide +kernel

theorem paid8 {z : ℕ} (hz : z < 8) : stripe chart49 amount 8 z = true := by
  exact block_ok w8z0 (by omega) (by omega)

private theorem w9z0 : block chart49 amount 9 0 9 = true := by decide +kernel

theorem paid9 {z : ℕ} (hz : z < 9) : stripe chart49 amount 9 z = true := by
  exact block_ok w9z0 (by omega) (by omega)

private theorem w10z0 : block chart49 amount 10 0 10 = true := by decide +kernel

theorem paid10 {z : ℕ} (hz : z < 10) : stripe chart49 amount 10 z = true := by
  exact block_ok w10z0 (by omega) (by omega)

private theorem w11z0 : block chart49 amount 11 0 11 = true := by decide +kernel

theorem paid11 {z : ℕ} (hz : z < 11) : stripe chart49 amount 11 z = true := by
  exact block_ok w11z0 (by omega) (by omega)

private theorem w12z0 : block chart49 amount 12 0 12 = true := by decide +kernel

theorem paid12 {z : ℕ} (hz : z < 12) : stripe chart49 amount 12 z = true := by
  exact block_ok w12z0 (by omega) (by omega)

private theorem w13z0 : block chart49 amount 13 0 13 = true := by decide +kernel

theorem paid13 {z : ℕ} (hz : z < 13) : stripe chart49 amount 13 z = true := by
  exact block_ok w13z0 (by omega) (by omega)

private theorem w14z0 : block chart49 amount 14 0 14 = true := by decide +kernel

theorem paid14 {z : ℕ} (hz : z < 14) : stripe chart49 amount 14 z = true := by
  exact block_ok w14z0 (by omega) (by omega)

private theorem w15z0 : block chart49 amount 15 0 15 = true := by decide +kernel

theorem paid15 {z : ℕ} (hz : z < 15) : stripe chart49 amount 15 z = true := by
  exact block_ok w15z0 (by omega) (by omega)

private theorem w16z0 : block chart49 amount 16 0 16 = true := by decide +kernel

theorem paid16 {z : ℕ} (hz : z < 16) : stripe chart49 amount 16 z = true := by
  exact block_ok w16z0 (by omega) (by omega)

private theorem w17z0 : block chart49 amount 17 0 17 = true := by decide +kernel

theorem paid17 {z : ℕ} (hz : z < 17) : stripe chart49 amount 17 z = true := by
  exact block_ok w17z0 (by omega) (by omega)

private theorem w18z0 : block chart49 amount 18 0 18 = true := by decide +kernel

theorem paid18 {z : ℕ} (hz : z < 18) : stripe chart49 amount 18 z = true := by
  exact block_ok w18z0 (by omega) (by omega)

private theorem w19z0 : block chart49 amount 19 0 19 = true := by decide +kernel

theorem paid19 {z : ℕ} (hz : z < 19) : stripe chart49 amount 19 z = true := by
  exact block_ok w19z0 (by omega) (by omega)

private theorem w20z0 : block chart49 amount 20 0 20 = true := by decide +kernel

theorem paid20 {z : ℕ} (hz : z < 20) : stripe chart49 amount 20 z = true := by
  exact block_ok w20z0 (by omega) (by omega)

private theorem w21z0 : block chart49 amount 21 0 21 = true := by decide +kernel

theorem paid21 {z : ℕ} (hz : z < 21) : stripe chart49 amount 21 z = true := by
  exact block_ok w21z0 (by omega) (by omega)

private theorem w22z0 : block chart49 amount 22 0 22 = true := by decide +kernel

theorem paid22 {z : ℕ} (hz : z < 22) : stripe chart49 amount 22 z = true := by
  exact block_ok w22z0 (by omega) (by omega)

private theorem w23z0 : block chart49 amount 23 0 23 = true := by decide +kernel

theorem paid23 {z : ℕ} (hz : z < 23) : stripe chart49 amount 23 z = true := by
  exact block_ok w23z0 (by omega) (by omega)

private theorem w24z0 : block chart49 amount 24 0 24 = true := by decide +kernel

theorem paid24 {z : ℕ} (hz : z < 24) : stripe chart49 amount 24 z = true := by
  exact block_ok w24z0 (by omega) (by omega)

private theorem w25z0 : block chart49 amount 25 0 25 = true := by decide +kernel

theorem paid25 {z : ℕ} (hz : z < 25) : stripe chart49 amount 25 z = true := by
  exact block_ok w25z0 (by omega) (by omega)

private theorem w26z0 : block chart49 amount 26 0 26 = true := by decide +kernel

theorem paid26 {z : ℕ} (hz : z < 26) : stripe chart49 amount 26 z = true := by
  exact block_ok w26z0 (by omega) (by omega)

private theorem w27z0 : block chart49 amount 27 0 27 = true := by decide +kernel

theorem paid27 {z : ℕ} (hz : z < 27) : stripe chart49 amount 27 z = true := by
  exact block_ok w27z0 (by omega) (by omega)

private theorem w28z0 : block chart49 amount 28 0 28 = true := by decide +kernel

theorem paid28 {z : ℕ} (hz : z < 28) : stripe chart49 amount 28 z = true := by
  exact block_ok w28z0 (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointData

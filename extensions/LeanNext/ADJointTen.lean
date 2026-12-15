module

public import LeanNext.ADJointBonus

/-!
paper/tex/pairs.tex, Proposition prop:pairs-long and (eq:pairs-window).
At minimum size ten the two endpoints of the allowed height range
coincide. This gives a second improvement in the ordinary step.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000

namespace Conjectures.Erdos272.Middle.ADJointTen
open ADJointBonus (checks checked Valid)
noncomputable section

private theorem low : checks 10 2950 0 11 = true := by decide +kernel
private theorem a11 : checks 10 2950 11 2 = true := by decide +kernel
private theorem a13 : checks 10 2950 13 2 = true := by decide +kernel
private theorem a15 : checks 10 2950 15 2 = true := by decide +kernel
private theorem a17 : checks 10 2950 17 1 = true := by decide +kernel
private theorem a18 : checks 10 2950 18 2 = true := by decide +kernel
private theorem high : checks 10 2950 20 64 = true := by decide +kernel

theorem valid : Valid 10 2950 := by
  intro a ha
  by_cases h1 : a < 11
  · exact checked low (by omega) (by omega)
  by_cases h2 : a < 13
  · exact checked a11 (by omega) (by omega)
  by_cases h3 : a < 15
  · exact checked a13 (by omega) (by omega)
  by_cases h4 : a < 17
  · exact checked a15 (by omega) (by omega)
  by_cases h5 : a < 18
  · exact checked a17 (by omega) (by omega)
  by_cases h6 : a < 20
  · exact checked a18 (by omega) (by omega)
  exact checked high (by omega) (by omega)

end
end Conjectures.Erdos272.Middle.ADJointTen

namespace Conjectures.Erdos272.Middle.ADJointBonus
open WorstPoint ReserveGrid ADCommonData
open scoped Classical

variable {F : Family} {W : Block} {n L : ℕ} {c : ℤ}

theorem ten (w : Witness F n c W) (hr : Right F c) (hm : W.card = 10)
    (hu : n ≤ 85) (one : ADCommonPrice.Ready chart98 98)
    (v : ℕ) (lo : W.card ≤ L) (tol : L ≤ W.card+8+v)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    ADSchedule.First F n c (2950+115*v) :=
  step w hr hm.ge hm.le hu one ADJointTen.valid v lo tol limit

end Conjectures.Erdos272.Middle.ADJointBonus

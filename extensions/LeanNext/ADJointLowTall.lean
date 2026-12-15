module

public import LeanNext.ADJointFirst

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and eq:pairs-window.
Use the strongest step-one price for heights 25 and greater
when at most 82 positions are available outside the pivot. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 24000
set_option maxHeartbeats 26000000

namespace Conjectures.Erdos272.Middle.ADJointLowTall
open WorstPoint ReserveGrid
open ADCommonData (chart98)
open ADJointFirst (checks checked Valid)

private theorem small : checks chart98 82 25 5660 0 17 = true := by decide +kernel
private theorem low : checks chart98 82 25 5660 17 4 = true := by decide +kernel
private theorem a21 : checks chart98 82 25 5660 21 2 = true := by decide +kernel
private theorem a23 : checks chart98 82 25 5660 23 1 = true := by decide +kernel
private theorem a24 : checks chart98 82 25 5660 24 2 = true := by decide +kernel
private theorem a26 : checks chart98 82 25 5660 26 3 = true := by decide +kernel
private theorem high : checks chart98 82 25 5660 29 53 = true := by decide +kernel

theorem valid : Valid chart98 82 25 5660 := by
  intro a ha
  by_cases b : a < 17
  · exact checked small (by omega) (by omega)
  by_cases c : a < 21
  · exact checked low (by omega) (by omega)
  by_cases d : a < 23
  · exact checked a21 (by omega) (by omega)
  by_cases e : a < 24
  · exact checked a23 (by omega) (by omega)
  by_cases f : a < 26
  · exact checked a24 (by omega) (by omega)
  by_cases g : a < 29
  · exact checked a26 (by omega) (by omega)
  exact checked high (by omega) (by omega)

theorem first {F : Family} {W : Block} {c : ℤ} {n : ℕ}
    (w : Witness F n c W) (hr : Right F c) (hm : 25 ≤ W.card)
    (hu : n ≤ 83) (one : ADCommonPrice.Ready chart98 98) :
    ADSchedule.First F n c 5660 :=
  ADJointFirst.step (M := 82) w hr hm (by omega) one (by decide) valid

end Conjectures.Erdos272.Middle.ADJointLowTall

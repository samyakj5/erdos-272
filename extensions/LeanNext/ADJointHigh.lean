module

public import LeanNext.ADJointApply
public import LeanNext.ADJointFirst
public import LeanNext.ADJointBoard90
public import LeanNext.ADJointBoard91
public import LeanNext.ADJointBoard92
public import LeanNext.ADJointBoard93

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
Use the same fee for a step-one window throughout boards 90 to 93. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointHigh
open WorstPoint ADCommonData ADJointNumbers
open ADJointData (amount)

variable {F : Family} {W Y : Block} {n h : ℕ} {c u : ℤ}

theorem rows (hn : 90 ≤ n) (hu : n ≤ 93) (lo : 6 ≤ h) (top : h ≤ 1+n/2) :
    ADJointTree.row amount 6340 n h = true := by
  interval_cases n
  · exact rows90 lo top
  · exact rows91 lo top
  · exact rows92 lo top
  exact rows93 lo top

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 90 ≤ n) (hu : n ≤ 93)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49)
    (positions : ADJointScan.Valid chart49 amount) : F.card ≤ szabo n := by
  have step : ADJointApply.First n 6340 := by
    intro G A a w' hr hm
    exact ADJointFirst.first w' hr hm hu one
  exact ADJointApply.bound w r hk (by omega) hu step mid positions (fun lo top => rows hn hu lo top)

end Conjectures.Erdos272.Middle.ADJointHigh

module

public import LeanNext.ADLeaves
public import LeanNext.ADTerminalNumbers
public import LeanNext.ADCommonData
public import LeanNext.ADParityChecks

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
Instantiate both interval charts, the step-one bound and the two
short-cell corrections, then apply the exhaustive arithmetic checks. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADTerminalConclusion
open Finset WorstPoint ADCommonData

variable {F : Family} {W Y : Block} {n : ℕ} {c u : ℤ}

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 94 ≤ n) (hu : n ≤ 99) : F.card ≤ szabo n := by
  have tables : ADLeaves.Tables chart49 chart32 :=
    ⟨ready49,ready32,valid49,valid32,ADParityChecks.all_checked⟩
  exact ADLeaves.bound w r hk hn hu ready98 flat98 tables ADTerminalNumbers.passed

theorem triples (hn : 94 ≤ n) (hu : n ≤ 99) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end Conjectures.Erdos272.Middle.ADTerminalConclusion

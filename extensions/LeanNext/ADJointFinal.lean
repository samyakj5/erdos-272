module

public import LeanNext.ADJointMarked
public import LeanNext.ADCommonData
public import LeanNext.ADTerminalConclusion
public import LeanNext.ADHundred

/-! paper/tex/pairs.tex, Propositions prop:pairs-long and prop:pairs-equal.
Discharge the two remaining interval-chart hypotheses at 83 and at
84 through 93. Above this range ADTerminalConclusion also instantiates
the smaller chart and the separate parity tests. This accounts for
all avoidance heights with second minimum three. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointFinal
open WorstPoint
open ADCommonData (ready98 ready49)

variable {F : Family} {W Y : Block} {n : ℕ} {c u : ℤ}

theorem board83 (w : Witness F 83 c W) (r : Second F c u Y) (hk : Y.card = 3) :
    F.card ≤ szabo 83 :=
  ADJointMarked.bound w r hk le_rfl (by decide) ready98 ready49

theorem boards84_93 (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 84 ≤ n) (hu : n ≤ 93) : F.card ≤ szabo n :=
  ADJointEnd.bound w r hk hn hu ready98 ready49

theorem boards83_99 (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 83 ≤ n) (hu : n ≤ 99) : F.card ≤ szabo n := by
  by_cases high : 94 ≤ n
  · exact ADTerminalConclusion.bound w r hk high hu
  by_cases atBottom : n = 83
  · subst n
    exact board83 w r hk
  exact boards84_93 w r hk (by omega) (by omega)

theorem triples83_99 (hn : 83 ≤ n) (hu : n ≤ 99) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := boards83_99 d.first d.second hk hn hu
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

theorem bound (w : Witness F n c W) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 83 ≤ n) (hu : n ≤ 299) : F.card ≤ szabo n := by
  by_cases small : n ≤ 99
  · exact boards83_99 w r hk hn small
  exact ADHundred.bound w r hk (by omega) hu

theorem triples (hn : 83 ≤ n) (hu : n ≤ 299) : MiddleBridge.Triples n := by
  by_cases small : n ≤ 99
  · exact triples83_99 hn small
  exact ADHundred.triples (by omega) hu

end Conjectures.Erdos272.Middle.ADJointFinal

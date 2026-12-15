module

public import LeanNext.ADJointFlexible
public import LeanNext.ADJointBoard86
public import LeanNext.ADJointBoard87
public import LeanNext.ADJointCut

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Use the length-dependent fee and the narrower anchor prices on boards
86 and 87, then retain the other estimates through board 93. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointAdvance
open Finset WorstPoint ReserveGrid ADCommonData ADJointNumbers
open ADJointFlexible (saving charge row)
open ADJointData (amount)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h : ℕ} {c u : ℤ}

theorem checked (hn : 86 ≤ n) (hu : n ≤ 87) (lo : 6 ≤ h) (top : h ≤ 1+n/2) :
    row n h = true := by
  interval_cases n
  · exact rows86 lo top
  exact rows87 lo top

theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 86 ≤ n) (hu : n ≤ 87) (hm : 6 ≤ W.card)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49) :
    F.card ≤ szabo n := by
  by_contra! big
  have top := HeightConclusion.height w big
  have cap := ADJointFlexible.price_ok w hu hm
  have enough : 2 ≤ n-saving W.card := by unfold saving; split_ifs <;> omega
  obtain ⟨t,step,save⟩ := ADJointFlexible.choice w hr r hk (by omega) hu hm cap
    (ADJointFlexible.allowed n W.card) one
  have sched := ADJointTree.can w hr hm (by omega) step mid ADJointData.valid
  exact big.not_ge (ADJointShift.of_row w hr r hk (by omega) (by omega) (by omega)
    cap enough sched save (checked hn hu hm top))

theorem bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 86 ≤ n) (hu : n ≤ 93)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49) :
    F.card ≤ szabo n := by
  by_cases high : 88 ≤ n
  · exact ADJointCut.bound w r hk high hu one mid
  by_cases low : W.card ≤ 5
  · exact ADJointApply.small w r hk (by omega) hu low
  have hm : 6 ≤ W.card := by omega
  rcases ReserveGrid.orientation w.good n c with hr|hr
  · exact oriented w hr r hk hn (by omega) hm one mid
  have rev := UnequalCentre.reverse_witness w
  have size : 6 ≤ (reflected n W).card := by simpa using hm
  have done := oriented rev hr (UnequalCentre.reverse_second r n) (by simpa using hk)
    hn (by omega) size one mid
  rwa [reflect_card] at done

theorem triples (hn : 86 ≤ n) (hu : n ≤ 93) (one : ADCommonPrice.Ready chart98 98)
    (mid : ADCommonPrice.Ready chart49 49) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu one mid
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADJointAdvance

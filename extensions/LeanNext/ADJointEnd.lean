module

public import LeanNext.ADJointBoard84
public import LeanNext.ADJointBoard85
public import LeanNext.ADJointTall
public import LeanNext.ADJointTen
public import LeanNext.ADClipSix
public import LeanNext.ADClipLow

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-window.
Use the adjusted fee at the middle heights and the improved step-one
estimate at height 25. The latter height also allows a direct count of
missing triples when all early steps are unoccupied. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointEnd
open Finset WorstPoint ReserveGrid ADCommonData ADJointNumbers
open ADJointNarrow (saving charge row)
open CoverGraph (Price avoidRows)
open ADJointData (amount)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h : ℕ} {c u : ℤ}

theorem checked (hn : 84 ≤ n) (hu : n ≤ 85) (lo : 6 ≤ h) (top : h ≤ 1+n/2) :
    row n h = true := by
  interval_cases n
  · exact rows84 lo top
  exact rows85 lo top

theorem price_ok (w : Witness F n c W) (hu : n ≤ 87) (hm : 6 ≤ W.card) :
    Price ((board n).erase c) (avoidRows F c) (n-saving W.card) := by
  unfold saving
  split
  · exact ADClipLow.nine w (by omega) hu
  split
  · exact ADClipLow.seven w (by omega) hu
  split
  · exact ADClipSix.six w (by omega) hu
  exact ADJointFlexible.price_ok w hu hm

theorem root_ok (hn : 84 ≤ n) (hu : n ≤ 85) (hh : h ≤ 16) :
    (n-1).choose 2-h-UnequalHigh.exceptional n ≤ 2*(n-1-h).choose 2 := by
  have x := Nat.choose_le_choose 2 (show 67 ≤ n-1-h by omega)
  have y := Nat.choose_le_choose 2 (show n-1 ≤ 84 by omega)
  have z : (84 : ℕ).choose 2 ≤ 2*(67 : ℕ).choose 2 := by decide +kernel
  omega

set_option maxHeartbeats 1200000 in
theorem choice (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 84 ≤ n) (hu : n ≤ 85) (hm : 6 ≤ W.card)
    (cap : Price ((board n).erase c) (avoidRows F c) (n-saving W.card))
    (one : ADCommonPrice.Ready chart98 98) :
    ∃ t, ADSchedule.First F n c t ∧
      ADJointShift.Shift F c n W.card (n-saving W.card) (charge n W.card) t := by
  unfold charge
  split
  · exact ⟨5979,ADJointTall.first w hr (by omega) hu one,le_rfl,.inl rfl⟩
  split
  next interval =>
    have arith : saving W.card ≤ 25 ∧ 8+W.card ≤ 18+saving W.card := by
      unfold saving ADJointFlexible.saving
      split_ifs <;> omega
    refine ADJointWide.choice w hr r hk (by omega) hu hm cap arith.1 arith.2
      (root_ok hn hu interval.2) one ?_
    intro L v lo tol limit
    unfold ADJointWide.baseFee
    split
    next ten => exact ADJointBonus.ten w hr ten hu one v lo tol limit
    exact ADJointBonus.first w hr interval.1 interval.2 hu one v lo tol limit
  have ok : ADJointFlexible.valid n W.card (saving W.card) := by
    rw [show saving W.card = ADJointFlexible.saving W.card by
      unfold saving
      split_ifs <;> omega]
    exact ADJointFlexible.allowed n W.card
  exact ADJointFlexible.choice w hr r hk (by omega) (by omega) hm cap ok one

set_option maxHeartbeats 1200000 in
theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 84 ≤ n) (hu : n ≤ 85) (hm : 6 ≤ W.card)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49) :
    F.card ≤ szabo n := by
  by_contra! big
  have top := HeightConclusion.height w big
  have cap := price_ok w (by omega) hm
  have enough : 2 ≤ n-saving W.card := by
    unfold saving ADJointFlexible.saving
    split_ifs <;> omega
  obtain ⟨t,step,save⟩ := choice w hr r hk hn hu hm cap one
  have sched := ADJointTree.can w hr hm (by omega) step mid ADJointData.valid
  have test := checked hn hu hm top
  unfold row at test
  split at test
  · exact big.not_ge (ADJointEmpty.of_row w hr r hk (by omega) (by omega) (by omega)
      cap enough sched save test)
  exact big.not_ge (ADJointShift.of_row w hr r hk (by omega) (by omega) (by omega)
    cap enough sched save test)

theorem bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 84 ≤ n) (hu : n ≤ 93)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49) :
    F.card ≤ szabo n := by
  by_cases high : 86 ≤ n
  · exact ADJointAdvance.bound w r hk high hu one mid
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

theorem triples (hn : 84 ≤ n) (hu : n ≤ 93) (one : ADCommonPrice.Ready chart98 98)
    (mid : ADCommonPrice.Ready chart49 49) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu one mid
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADJointEnd

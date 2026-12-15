module

public import LeanNext.ADJointBoard82
public import LeanNext.ADJointBonusLow
public import LeanNext.ADJointMarkShort
public import LeanNext.ADJointTwenty

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and Lemma lem:pairs-graph.
Use one exterior budget through length fifty and another through
fifty-five. Longer intervals give the necessary savings directly. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointBridge82
open Finset WorstPoint ReserveGrid ADCommonData ADJointNumbers
open ADJointBoard82 (saving charge target baseFee)
open CoverGraph (Price avoidRows)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h a L : ℕ} {c u : ℤ}

theorem ordinary (w : Witness F n c W) (hr : Right F c)
    (hu : n ≤ 82) (one : ADCommonPrice.Ready chart98 98)
    (v : ℕ) (lo : W.card ≤ L) (tol : L ≤ W.card+8+v)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    ADSchedule.First F n c (baseFee W.card + 115*v) := by
  unfold baseFee
  split
  next mid =>
    by_cases ten : W.card = 10
    · exact ADJointBonus.ten w hr ten (by omega) one v lo tol limit
    exact ADJointBonusLow.low w hr mid.1 (by omega) hu one v lo tol limit
  split
  next mid =>
    exact ADJointBonus.first w hr (by omega) mid.2 (by omega) one v lo tol limit
  have pass := ADJointCurve.transfer ADJointFlexible.fee (by decide) v
  exact ADJointLimit.first w hr one (by omega) pass lo (by omega) limit

theorem root_ok (top : h ≤ 24) :
    ((82:ℕ)-1).choose 2-h-UnequalHigh.exceptional 82 ≤ 2*(82-1-h).choose 2 := by
  have y := Nat.choose_le_choose 2 (show 57 ≤ 82-1-h by omega)
  have z : ((82:ℕ)-1).choose 2-UnequalHigh.exceptional 82 ≤ 2*(57:ℕ).choose 2 :=
    by decide +kernel
  omega

set_option maxHeartbeats 1600000 in
theorem choice (w : Witness F 82 c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : 6 ≤ W.card)
    (cap : Price ((board 82).erase c) (avoidRows F c) (82-a)) (ha : a ≤ W.card)
    (one : ADCommonPrice.Ready chart98 98) :
    ∃ t, ADSchedule.First F 82 c t ∧
      ADJointShift.Shift F c 82 W.card (82-a) (charge W.card a) t := by
  unfold charge
  split
  · exact ⟨5660,ADJointLowTall.first w hr (by omega) (by decide) one,le_rfl,.inl rfl⟩
  have rooted := root_ok (show W.card ≤ 24 by omega)
  by_cases large : ∃ S ∈ visitors F c 1, 50 < S.card
  · obtain ⟨S,hs,wide⟩ := large
    have high := ADJointFirst.first w hr hm (by decide) one
    refine ⟨target W.card a + 115*(36-a),ADJointLower.first_le high
      (by unfold target; omega),Nat.le_add_right ..,.inr ⟨?_,rooted⟩⟩
    by_cases big : 55 < S.card
    · have := ADJointCrossLow.cross w r hk (by omega) (by decide) (by decide) cap
        (by omega) hs big (by decide)
      omega
    have := ADJointBoth.limit w r hk (by omega) (by decide) cap
      (by omega) hs wide ADJointMarkCheck.valid (by omega)
    omega
  push Not at large
  let q := max (W.card+8) (13+a)
  have applyAt (v : ℕ) (small : ∀ S ∈ visitors F c 1, S.card ≤ q+v) :
      ADSchedule.First F 82 c (target W.card a+115*v) := by
    let z := 13+a-W.card-8+v
    have step := ordinary w hr (by decide) one z (show W.card ≤ q+v by unfold q; omega)
      (by unfold q z; omega) small
    exact ADJointLower.first_le step (by unfold target z; omega)
  by_cases short : ∀ S ∈ visitors F c 1, S.card ≤ q
  · have step := applyAt 0 (by simpa using short)
    rw [Nat.mul_zero,Nat.add_zero] at step
    exact ⟨_,step,le_rfl,.inl rfl⟩
  push Not at short
  obtain ⟨S,hs,long⟩ := short
  obtain ⟨I,hi,maximal⟩ := exists_max_image (visitors F c 1) Finset.card ⟨S,hs⟩
  have wide := long.trans_le (maximal S hs)
  have low := large I hi
  let v := I.card-q
  have step := applyAt v (fun T hT => (maximal T hT).trans (by unfold v; omega))
  have cut := ADJointBoth.limit w r hk (by omega) (by decide) cap (by omega)
    hi (by omega : I.card-1 < I.card) ADJointMarkShort.valid (by omega)
  refine ⟨_,step,Nat.le_add_right ..,.inr ⟨?_,rooted⟩⟩
  unfold v q
  omega

theorem oriented (w : Witness F 82 c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : 6 ≤ W.card)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49)
    (cap : Price ((board 82).erase c) (avoidRows F c) (82-saving W.card)) :
    F.card ≤ szabo 82 := by
  by_cases special : W.card = 25
  · exact ADJointTwenty.oriented w hr r hk special one mid
  by_contra! big
  have top := HeightConclusion.height w big
  have low : saving W.card ≤ W.card := by unfold saving; split_ifs <;> omega
  obtain ⟨t,step,save⟩ := choice w hr r hk hm cap low one
  exact big.not_ge (ADJointPairTree.of_row w hr r hk hm cap (by omega)
    step mid save (ADJointBoard82.checked hm (by omega) special))

end
end Conjectures.Erdos272.Middle.ADJointBridge82

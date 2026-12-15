module

public import LeanNext.ADJointBoard83
public import LeanNext.ADJointLowTall
public import LeanNext.ADJointMarkCheck

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and Lemma lem:pairs-graph.
Use the first marked point outside the longest visiting interval to
move the graph savings to the ordinary-step estimate. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointMarked
open Finset WorstPoint ReserveGrid ADCommonData ADJointNumbers
open ADJointMarkRates (saving charge target baseFee)
open CoverGraph (Price avoidRows)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {n h a L : ℕ} {c u : ℤ}

theorem ordinary (w : Witness F n c W) (hr : Right F c)
    (hu : n ≤ 83) (one : ADCommonPrice.Ready chart98 98)
    (v : ℕ) (lo : W.card ≤ L) (tol : L ≤ W.card+8+v)
    (limit : ∀ S ∈ visitors F c 1, S.card ≤ L) :
    ADSchedule.First F n c (baseFee W.card + 115*v) := by
  unfold baseFee
  split
  next mid =>
    unfold ADJointWide.baseFee
    split
    next ten => exact ADJointBonus.ten w hr ten (by omega) one v lo tol limit
    exact ADJointBonus.first w hr mid.1 mid.2 (by omega) one v lo tol limit
  have pass := ADJointCurve.transfer ADJointFlexible.fee (by decide) v
  exact ADJointLimit.first w hr one (by omega) pass lo (by omega) limit

set_option maxHeartbeats 1400000 in
theorem choice (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 83) (hm : 6 ≤ W.card)
    (cap : Price ((board n).erase c) (avoidRows F c) (n-a)) (ha : a ≤ W.card)
    (one : ADCommonPrice.Ready chart98 98) :
    ∃ t, ADSchedule.First F n c t ∧
      ADJointShift.Shift F c n W.card (n-a) (charge n W.card a) t := by
  unfold charge
  split
  · exact ⟨5660,ADJointLowTall.first w hr (by omega) hu one,le_rfl,.inl rfl⟩
  have high := ADJointFirst.first w hr hm (by omega) one
  split
  case isFalse => exact ⟨6340,high,le_rfl,.inl rfl⟩
  next active =>
    rw [ADJointFlexible.applyCut,decide_eq_true_eq,UnequalHigh.pair_eq,
      UnequalHigh.pair_eq] at active
    by_cases large : ∃ S ∈ visitors F c 1, 54 < S.card
    · obtain ⟨S,hs,wide⟩ := large
      have cut := ADJointCrossLow.cross w r hk (by omega) hn (by omega) cap
        (by omega) hs wide (by decide)
      refine ⟨target W.card a + 115*(35-a),ADJointLower.first_le high
        (by unfold target; omega),Nat.le_add_right ..,.inr ⟨?_,active.2⟩⟩
      omega
    push Not at large
    let q := max (W.card+8) (14+a)
    have applyAt (v : ℕ) (small : ∀ S ∈ visitors F c 1, S.card ≤ q+v) :
        ADSchedule.First F n c (target W.card a+115*v) := by
      let z := 14+a-W.card-8+v
      have step := ordinary w hr hu one z (show W.card ≤ q+v by unfold q; omega)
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
    have cut := ADJointBoth.limit w r hk (by omega) hu cap (by omega)
      hi (by omega : I.card-1 < I.card) ADJointMarkCheck.valid (by omega)
    refine ⟨_,step,Nat.le_add_right ..,.inr ⟨?_,active.2⟩⟩
    unfold v q
    omega

set_option maxHeartbeats 1200000 in
theorem oriented (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 83) (hm : 6 ≤ W.card)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49)
    (ok : W.card ≤ 1+n/2 → row83 n W.card = true) : F.card ≤ szabo n := by
  by_contra! big
  have top := HeightConclusion.height w big
  have cap := ADJointMarkRates.price_ok w (by omega) hm
  have enough := ADJointMarkRates.enough hn top
  have low : saving W.card ≤ W.card := by
    unfold saving ADJointNarrow.saving ADJointFlexible.saving
    split_ifs <;> omega
  obtain ⟨t,step,save⟩ := choice w hr r hk hn hu hm cap low one
  have sched := ADJointTree.can w hr hm (by omega) step mid ADJointData.valid
  have test := ok top
  unfold row83 at test
  split at test
  · exact big.not_ge (ADJointEmpty.of_row w hr r hk (by omega) (by omega) (by omega)
      cap enough sched save test)
  exact big.not_ge (ADJointShift.of_row w hr r hk (by omega) (by omega) (by omega)
    cap enough sched save test)

theorem bound (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hn : 83 ≤ n) (hu : n ≤ 93)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49) :
    F.card ≤ szabo n := by
  by_cases high : 84 ≤ n
  · exact ADJointEnd.bound w r hk high hu one mid
  by_cases low : W.card ≤ 5
  · exact ADJointApply.small w r hk (by omega) hu low
  have hm : 6 ≤ W.card := by omega
  have eq : n = 83 := by omega
  subst n
  rcases ReserveGrid.orientation w.good 83 c with hr|hr
  · exact oriented w hr r hk (by omega) (by omega) hm one mid (rows83 hm)
  have rev := UnequalCentre.reverse_witness w
  have size : 6 ≤ (reflected 83 W).card := by simpa using hm
  have done := oriented rev hr (UnequalCentre.reverse_second r 83) (by simpa using hk)
    (by omega) (by omega) size one mid (rows83 size)
  rwa [reflect_card] at done

theorem triples (hn : 83 ≤ n) (hu : n ≤ 93) (one : ADCommonPrice.Ready chart98 98)
    (mid : ADCommonPrice.Ready chart49 49) : MiddleBridge.Triples n := by
  intro G b p v D Z d hk
  have h := bound d.first d.second hk hn hu one mid
  exact ⟨fun _ _ _ => h,fun _ _ _ => h⟩

end
end Conjectures.Erdos272.Middle.ADJointMarked

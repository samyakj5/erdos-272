module

public import LeanNext.ADJointMarked
public import LeanNext.ADJointAxisGraph

/-! paper/tex/pairs.tex, Proposition prop:pairs-long, eq:pairs-budget.
At 82 points and avoidance height 25, a long visiting interval
reduces the graph count enough to apply the rooted estimate.
Otherwise the missing long corner lowers the first-step charge. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointTwenty
open Finset WorstPoint ReserveGrid CoverGraph ADCommonData
open ADDepthCharge (expense pay)
open ADJointTree (cost)
open ADJointData (amount)
open StarIntervalTable (scan scan_sound)
open scoped BigOperators Classical
noncomputable section

variable {F : Family} {W Y : Block} {c u : ℤ} {k : ℕ}

def test (k : ℕ) :=
  if k = 0 then ADJointAxisGraph.test 82 25 6 57 else
  (!ADTree.possible 6 k 82 25) ||
    (decide (ADSeries.fits 82 6 0 (pay 82 25 k)) &&
      (ADSharpHigh.test 82 25 (expense (cost amount 5200 82 25) 6 k 82 25) 57 &&
        decide (expense (cost amount 5660 82 25) 6 k 82 25 ≤ 10219)))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 16000000 in
theorem checked : scan test 33 = true := by decide +kernel

theorem long (w : Witness F 82 c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hm : W.card = 25) (cap : Price ((board 82).erase c) (avoidRows F c) 57)
    {I : Block} (hi : I ∈ visitors F c 1) (wide : 48 < I.card) :
    (avoidRows F c).card ≤ 214 := by
  by_cases big : 54 < I.card
  · have := ADJointCrossLow.cross w r hk (by omega) (by decide) (by decide)
      cap (by decide) hi big (by decide)
    omega
  have := ADJointBoth.limit w r hk (by omega) (by decide) cap (by decide)
    hi wide ADJointMarkCheck.valid (by omega)
  omega

set_option maxHeartbeats 1600000 in
theorem oriented (w : Witness F 82 c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hm : W.card = 25)
    (one : ADCommonPrice.Ready chart98 98) (mid : ADCommonPrice.Ready chart49 49) :
    F.card ≤ szabo 82 := by
  have cap : Price ((board 82).erase c) (avoidRows F c) 57 := by
    have a := ADClip87.cap w (by omega) (by decide)
    rw [hm] at a
    exact a
  obtain ⟨k,small,v⟩ := ADDepth.classify F c 6
  have ok := scan_sound checked (show k < 33 from small)
  rw [test] at ok
  by_cases empty : k = 0
  · subst k
    rw [ite_eq_left rfl] at ok
    exact ADJointAxisGraph.from_test w r hk (by decide) (by omega) cap
      (by decide) (by decide) v (by rw [hm]; exact ok)
  have valid := ADTree.feasible w hr v
  rw [hm] at valid
  simp only [ite_eq_right empty,valid,Bool.not_true,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq] at ok
  have fits : ADSeries.fits 82 6 0 (pay 82 W.card k) := by rw [hm]; exact ok.1
  by_cases large : ∃ I ∈ visitors F c 1, 48 < I.card
  · obtain ⟨I,hi,wide⟩ := large
    have hit := long w r hk hm cap hi wide
    have step := ADJointLowTall.first w hr (by omega) (by decide) one
    have sched := ADJointTree.can w hr (by omega) (by decide) step mid ADJointData.valid
      6 le_rfl (by decide)
    have budget := ADDepthCharge.charge w hr (by decide) (by omega) (by decide) v sched fits
    rw [hm] at budget
    have bound := ok.2.2
    have rooted := PairRay.rooted w.good w.inside w.point w.misses
    rw [hm] at rooted
    exact ADWideGraph.finish (E := 10219) (J := 2*(82-1-25).choose 2)
      w r hk (by omega) hit (by omega) (by decide +kernel)
  push Not at large
  have step := ADJointMarked.ordinary w hr (by decide) one 15
    (show W.card ≤ 48 by omega) (by omega) large
  rw [hm] at step
  have lead : ADSchedule.First F 82 c 5200 := ADJointLower.first_le step (by decide)
  have sched := ADJointTree.can w hr (by omega) (by decide) lead mid ADJointData.valid
    6 le_rfl (by decide)
  have budget := ADDepthCharge.charge w hr (by decide) (by omega) (by decide) v sched fits
  rw [Nat.mul_zero,Nat.add_zero,hm] at budget
  have checks := ADSharpHigh.test_ok ok.2.1
  exact ADLowerTree.priced_bound w r hk (by omega) budget cap (by decide)
    (by rw [hm]; exact checks)

end
end Conjectures.Erdos272.Middle.ADJointTwenty

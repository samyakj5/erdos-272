module

public import LeanNext.ADJointPureSum
public import LeanNext.ADJointShift

/-! paper/tex/pairs.tex, Proposition prop:pairs-long and Lemma lem:pairs-graph.
In the absence of occupied early steps use the pure rectangle reserve.
The last graph branch bounds the total of the regular and crooked
triples, so we can count just the regular triples in the step charges. -/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointEmpty
open Finset WorstPoint ReserveGrid CoverGraph
open UnequalHigh (pairCount pair_eq exceptional)
open ADJointPureSum (total)
open StarIntervalTable (scan scan_sound)
open scoped BigOperators
noncomputable section

variable {F : Family} {W Y : Block} {n h g M p t : ℕ} {c u : ℤ} {C : ℕ → ℕ → ℕ}

def test (n h g M : ℕ) : Bool :=
  let E := total n
  let twice := 2*pairCount (n-1-h)
  let credits := max twice (pairCount (n-1)-h-exceptional n)
  let top := 230*(n+(n-1)/4)
  decide (ADSeries.fits n g 0 (ADDepthCharge.pay n h 0)) &&
    (scan (fun i => decide (StarEarly.fee n h (g+1+i) = 0)) (n-g) &&
    (decide (2*(E+45*h+115*(3*M-2)) < top+15*twice) &&
      decide (2*(E+15*h+115*(4*M-4)) < top+15*credits)))

theorem from_test (w : Witness F n c W) (r : Second F c u Y) (hk : Y.card = 3)
    (hu : n ≤ 87) (hm : 5 ≤ W.card)
    (price : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (room : g ≤ n) (v : ADDepth.Valid F c g 0)
    (ok : test n W.card g M = true) : F.card ≤ szabo n := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,pair_eq] at ok
  obtain ⟨fits,late,small,large⟩ := ok
  have far (d : ℕ) (hd : g < d) (hd' : d ≤ n) : StarEarly.fee n W.card d = 0 := by
    have f := of_decide_eq_true (scan_sound late (show d-(g+1) < n-g by omega))
    rwa [show g+1+(d-(g+1)) = d by omega] at f
  have bill := ADJointPureSum.charge w hu (by omega) room v fits far
  by_cases few : (avoidRows F c).card ≤ 3*M-2
  · have triple := UnequalEnd.regular_triples w (by omega)
    exact ADWideGraph.finish w r hk (E := total n + 45*W.card) (by omega) few
      (J := 2*(n-1-W.card).choose 2)
      (by have := PairRay.rooted w.good w.inside w.point w.misses; omega) small
  have bounds := CoverGraph.bounds w r hk (by omega) price enough
  have ma := bounds.2 (lt_of_not_ge few)
  have g' := graph w r hk (by omega)
  have triple := (UnequalEnd.all_triples w (by omega) g').trans
    (g'.matching_card ma.1 (avoider_cover w w.misses))
  exact ADWideGraph.finish w r hk (E := total n + 15*W.card) (by omega) bounds.1
    (ADWideGraph.saved w ma.2) large

def active (C : ℕ → ℕ → ℕ) (p n h M : ℕ) :=
  scan (fun j => ADTree.tree (ADJointTree.cost C p n h) (ADJointShift.leaf C p n h M)
    n h M 4 6 (j+1)) 32

def row (C : ℕ → ℕ → ℕ) (p n h M : ℕ) :=
  test n h 6 M && active C p n h M

theorem active_at {j : ℕ} (ok : active C p n h M = true) (small : j < 32) :
    ADTree.tree (ADJointTree.cost C p n h) (ADJointShift.leaf C p n h M)
      n h M 4 6 (j+1) = true := by
  unfold active at ok
  exact scan_sound (f := fun i => ADTree.tree (ADJointTree.cost C p n h)
    (ADJointShift.leaf C p n h M) n h M 4 6 (i+1)) (len := 32) (i := j) ok small

set_option maxHeartbeats 1200000 in
theorem of_row (w : Witness F n c W) (hr : Right F c) (r : Second F c u Y)
    (hk : Y.card = 3) (hn : 80 ≤ n) (hu : n ≤ 87) (hm : 5 ≤ W.card)
    (price : Price ((board n).erase c) (avoidRows F c) M) (enough : 2 ≤ M)
    (can : ∀ g, 6 ≤ g → g ≤ 10 → ADDepthCharge.Can F n c g (ADJointTree.cost C t n W.card))
    (save : ADJointShift.Shift F c n W.card M p t)
    (ok : row C p n W.card M = true) : F.card ≤ szabo n := by
  have parts : test n W.card 6 M = true ∧ active C p n W.card M = true := by
    rw [row,Bool.and_eq_true] at ok
    exact ok
  obtain ⟨k,bound,v⟩ := ADDepth.classify F c 6
  cases k with
  | zero => exact from_test (g := 6) w r hk hu hm price enough (by omega) v parts.1
  | succ j =>
    have small : j < 32 := by
      have h : j+1 < 33 := bound
      omega
    have yes := active_at (C := C) (p := p) (n := n) (h := W.card)
      (M := M) (j := j) parts.2 small
    exact ADJointShift.of_tree (fuel := 4) (g := 6) (k := j+1)
      (C := C) (p := p) (t := t) (M := M)
      w hr r hk hn (by omega) hm price enough can save
      (by decide) (by decide : 6+4 ≤ 10) bound v yes

end
end Conjectures.Erdos272.Middle.ADJointEmpty

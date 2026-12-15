module

public import LeanNext.ADJointAxis
public import LeanNext.ADJointEmpty

/-!
For an empty mixed-step mask use the axial deduction on the pure
rectangles. The surcharge is 100 per regular triple. Below the
matching threshold there are at most three such triples per point
of the first avoider. Above it the matching gives at most one per
point even when crooked triples are included.
-/

@[expose] public section
set_option autoImplicit false
set_option warningAsError true

namespace Conjectures.Erdos272.Middle.ADJointAxisGraph
open Finset WorstPoint ReserveGrid CoverGraph
open UnequalHigh (pairCount pair_eq exceptional)
open ADJointAxis (total)
open StarIntervalTable (scan scan_sound)
open scoped BigOperators
noncomputable section

variable {F : Family} {W Y : Block} {n g M : ℕ} {c u : ℤ}

def test (n h g M : ℕ) : Bool :=
  let E := total n
  let twice := 2*pairCount (n-1-h)
  let credits := max twice (pairCount (n-1)-h-exceptional n)
  let top := 230*(n+(n-1)/4)
  decide (ADSeries.fits n g 0 (ADDepthCharge.pay n h 0)) &&
    (scan (fun i => decide (StarEarly.fee n h (g+1+i) = 0)) (n-g) &&
    (decide (2*(E+300*h+115*(3*M-2)) < top+15*twice) &&
      decide (2*(E+100*h+115*(4*M-4)) < top+15*credits)))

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
  have bill := ADJointAxis.charge w hu (by omega) room v fits far
  by_cases few : (avoidRows F c).card ≤ 3*M-2
  · have triple := UnequalEnd.regular_triples w (by omega)
    exact ADWideGraph.finish w r hk (E := total n + 300*W.card) (by omega) few
      (J := 2*(n-1-W.card).choose 2)
      (by have := PairRay.rooted w.good w.inside w.point w.misses; omega) small
  have bounds := CoverGraph.bounds w r hk (by omega) price enough
  have ma := bounds.2 (lt_of_not_ge few)
  have g' := graph w r hk (by omega)
  have triple := (UnequalEnd.all_triples w (by omega) g').trans
    (g'.matching_card ma.1 (avoider_cover w w.misses))
  exact ADWideGraph.finish w r hk (E := total n + 100*W.card) (by omega) bounds.1
    (ADWideGraph.saved w ma.2) large

end
end Conjectures.Erdos272.Middle.ADJointAxisGraph

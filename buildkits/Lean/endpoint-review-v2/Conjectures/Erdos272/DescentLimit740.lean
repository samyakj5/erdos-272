module

public import Conjectures.Erdos272.DescentLowerGiven
public import Conjectures.Erdos272.DescentSlabs740
public import Conjectures.Erdos272.DescentReg

/-! The high-witness bound for 740 through 999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators


namespace WorstPoint
open ReserveGrid Dominant
variable {n : ℕ} {F : Family} {B : Block} {c : ℤ}

set_option maxRecDepth 40000 in
set_option maxHeartbeats 10000000 in
theorem toll740 : PairRay.Descent.toll 999 999 ≤ 22038*740 := by decide +kernel

theorem Witness.dominant740 (wit : Witness F n c B) (hn : 740 ≤ n) (hu : n ≤ 999)
    (hr : 4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1664*n^2)
    (hh : 2*n < 25*B.card) : F.card ≤ szabo n :=
  wit.lower_given (by decide : 632 ≤ 740) hn (PairRay.Descent.budget hn hu toll740)
    slabs740_pass (fun _ => weighted551 wit.good wit.inside wit.point (by omega) hu)
    fineTotal_mono hr hh

theorem Witness.high740 (wit : Witness F n c B) (hn : 740 ≤ n) (hu : n ≤ 999)
    (hh : 2*n < 25*B.card) : F.card ≤ szabo n :=
  wit.dominant740 hn hu (wit.regular632 (by omega) hu) hh

end WorstPoint
end
end Conjectures.Erdos272

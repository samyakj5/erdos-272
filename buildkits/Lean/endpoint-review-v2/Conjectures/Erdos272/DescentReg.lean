module

public import Conjectures.Erdos272.ReachReg

/-! An absolute regular budget for smaller boards. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

namespace WorstPoint
variable {c : ℤ} {n : ℕ} {B : Block} {F : Family}
set_option maxRecDepth 80000 in
set_option maxHeartbeats 42000000 in
theorem reach_regular_lower : reachCheckBase 3 0 632 368 = true := by decide +kernel



theorem Witness.regular632 (w : Witness F n c B) (hn : 632 ≤ n) (hu : n ≤ 999) :
    4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1664*n^2 := by
  have hs := w.bare_mill_cap
  have hv := reachBase_sound reach_regular_lower hn (by omega)
  omega

end WorstPoint
end
end Conjectures.Erdos272

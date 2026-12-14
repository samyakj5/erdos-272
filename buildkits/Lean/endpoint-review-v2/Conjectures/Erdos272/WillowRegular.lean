module

public import Conjectures.Erdos272.FourHundredRegular

/-! An absolute regular budget for the intermediate boards. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
namespace WorstPoint

variable {x y z a c u : ℤ} {d e k L M r v w n j i m : ℕ} {S T B Y : Block} {F G : Family}

set_option maxRecDepth 80000 in
set_option maxHeartbeats 42000000 in
theorem willow_regular_check : fourHundredCheckBase 3 0 369 31 = true := by decide +kernel

variable {c : ℤ}

theorem Witness.regular369 (w : Witness F n c B) (hn : 369 ≤ n) (hu : n ≤ 399) :
    4000*(regular F).card+1000*Holes.deficit n (ordinary F) ≤ 1672*n^2 := by
  have hs := w.bare_mill_cap
  have hv := fourHundredBase_sound willow_regular_check hn (by omega)
  omega

end WorstPoint
end
end Conjectures.Erdos272






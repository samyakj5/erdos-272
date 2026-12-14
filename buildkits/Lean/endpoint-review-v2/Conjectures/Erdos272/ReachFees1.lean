module

public import Conjectures.Erdos272.ReachBudget

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Reach

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem reach1320Fee1335 : PairRay.Descent.toll 1335 1335 ≤ 17540160 := by decide +kernel

theorem reach1320Fee1371 : PairRay.Descent.toll 1371 1371 ≤ 17652568 := by decide +kernel

theorem reach1320Fee1392 : PairRay.Descent.toll 1392 1392 ≤ 17711760 := by decide +kernel

theorem reach1320Fee1422 : PairRay.Descent.toll 1422 1422 ≤ 17804444 := by decide +kernel

theorem reach1320Fee1499 : PairRay.Descent.toll 1499 1499 ≤ 18033778 := by decide +kernel

end
end Conjectures.Erdos272

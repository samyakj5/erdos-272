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

theorem reach1320Fee1349 : PairRay.Descent.toll 1349 1349 ≤ 17581270 := by decide +kernel

theorem reach1320Fee1374 : PairRay.Descent.toll 1374 1374 ≤ 17657640 := by decide +kernel

theorem reach1320Fee1409 : PairRay.Descent.toll 1409 1409 ≤ 17769024 := by decide +kernel

theorem reach1320Fee1449 : PairRay.Descent.toll 1449 1449 ≤ 17887320 := by decide +kernel

end
end Conjectures.Erdos272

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

theorem reach1320Fee1329 : PairRay.Descent.toll 1329 1329 ≤ 17519040 := by decide +kernel

theorem reach1320Fee1355 : PairRay.Descent.toll 1355 1355 ≤ 17598240 := by decide +kernel

theorem reach1320Fee1385 : PairRay.Descent.toll 1385 1385 ≤ 17693100 := by decide +kernel

theorem reach1320Fee1421 : PairRay.Descent.toll 1421 1421 ≤ 17804160 := by decide +kernel

theorem reach1320Fee1458 : PairRay.Descent.toll 1458 1458 ≤ 17914050 := by decide +kernel

end
end Conjectures.Erdos272

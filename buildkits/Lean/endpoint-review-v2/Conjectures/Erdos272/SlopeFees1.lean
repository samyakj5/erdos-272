module

public import Conjectures.Erdos272.SlopeApply

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Slope

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem slope1200Fee1249 : PairRay.Descent.toll 1249 1249 ≤ 17254800 := by decide +kernel

theorem slope1200Fee1290 : PairRay.Descent.toll 1290 1290 ≤ 17386050 := by decide +kernel

end
end Conjectures.Erdos272

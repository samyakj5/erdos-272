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

theorem slope1200Fee1229 : PairRay.Descent.toll 1229 1229 ≤ 17181600 := by decide +kernel

theorem slope1200Fee1286 : PairRay.Descent.toll 1286 1286 ≤ 17373600 := by decide +kernel

end
end Conjectures.Erdos272

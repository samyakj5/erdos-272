module

public import Conjectures.Erdos272.AscentTableSoloCell1100k25
public import Conjectures.Erdos272.AscentApply

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.Ascent

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem priceSoloCell1100k25 : ascentToll policySoloCell1100k25 26 := by
  unfold ascentToll
  decide +kernel

end
end Conjectures.Erdos272

module

public import Conjectures.Erdos272.HitTableBoth1000k14
public import Conjectures.Erdos272.HitApply

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.HitCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem priceBoth1000k14 : hitToll policyBoth1000k14 15 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

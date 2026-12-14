module

public import Conjectures.Erdos272.HitTableBoth1040k23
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

theorem priceBoth1040k23 : hitToll policyBoth1040k23 23 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

module

public import Conjectures.Erdos272.MangroveCell

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

open WorstPoint ShortBound ShortBound.CoveCheck

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem feeFir7b9n519k36 : exactWidth 7 519 23595 36 19 = true := by decide +kernel

theorem priceFir7b9n519k36 : hitToll ⟨519, 537, 36, 10, 17426, 83595, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n538k36 : exactWidth 7 538 25539 36 37 = true := by decide +kernel

theorem priceFir7b9n538k36 : hitToll ⟨538, 574, 36, 10, 17012, 85539, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b7n500k37 : exactWidth 7 500 19503 37 19 = true := by decide +kernel

theorem priceFir7b7n500k37 : hitToll ⟨500, 518, 37, 8, 18360, 79503, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeFir8b8n500k37 : exactWidth 8 500 21017 37 19 = true := by decide +kernel

theorem priceFir8b8n500k37 : hitToll ⟨500, 518, 37, 9, 18360, 81017, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeFir9b9n500k37 : exactWidth 9 500 22459 37 19 = true := by decide +kernel

theorem priceFir9b9n500k37 : hitToll ⟨500, 518, 37, 10, 18360, 82459, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b7n519k37 : exactWidth 7 519 21815 37 19 = true := by decide +kernel

theorem priceFir7b7n519k37 : hitToll ⟨519, 537, 37, 8, 17723, 81815, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeFir8b9n519k37 : exactWidth 8 519 23278 37 19 = true := by decide +kernel

theorem priceFir8b9n519k37 : hitToll ⟨519, 537, 37, 10, 17723, 83278, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n538k37 : exactWidth 7 538 23821 37 37 = true := by decide +kernel

theorem priceFir7b9n538k37 : hitToll ⟨538, 574, 37, 10, 17301, 83821, true⟩ 37 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

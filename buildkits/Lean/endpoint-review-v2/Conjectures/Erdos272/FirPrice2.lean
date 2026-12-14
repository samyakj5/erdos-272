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

theorem feeFir9b9n500k30 : exactWidth 9 500 35455 30 75 = true := by decide +kernel

theorem priceFir9b9n500k30 : hitToll ⟨500, 574, 30, 10, 17256, 95455, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b7n500k31 : exactWidth 7 500 30631 31 38 = true := by decide +kernel

theorem priceFir7b7n500k31 : hitToll ⟨500, 537, 31, 8, 17271, 90631, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeFir8b9n500k31 : exactWidth 8 500 32145 31 38 = true := by decide +kernel

theorem priceFir8b9n500k31 : hitToll ⟨500, 537, 31, 10, 17271, 92145, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n538k31 : exactWidth 7 538 34183 31 37 = true := by decide +kernel

theorem priceFir7b9n538k31 : hitToll ⟨538, 574, 31, 10, 16075, 91804, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b8n500k32 : exactWidth 7 500 28766 32 38 = true := by decide +kernel

theorem priceFir7b8n500k32 : hitToll ⟨500, 537, 32, 9, 17436, 88766, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem feeFir9b9n500k32 : exactWidth 9 500 31721 32 38 = true := by decide +kernel

theorem priceFir9b9n500k32 : hitToll ⟨500, 537, 32, 10, 17436, 91721, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n538k32 : exactWidth 7 538 32448 32 37 = true := by decide +kernel

theorem priceFir7b9n538k32 : hitToll ⟨538, 574, 32, 10, 16233, 91928, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b8n500k33 : exactWidth 7 500 26906 33 38 = true := by decide +kernel

theorem priceFir7b8n500k33 : hitToll ⟨500, 537, 33, 9, 17765, 86906, true⟩ 33 := by
  unfold hitToll
  decide +kernel

theorem feeFir9b9n500k33 : exactWidth 9 500 29861 33 38 = true := by decide +kernel

theorem priceFir9b9n500k33 : hitToll ⟨500, 537, 33, 10, 17765, 89861, true⟩ 33 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n538k33 : exactWidth 7 538 30716 33 37 = true := by decide +kernel

theorem priceFir7b9n538k33 : hitToll ⟨538, 574, 33, 10, 16537, 90716, true⟩ 33 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

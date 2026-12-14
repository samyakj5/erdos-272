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

theorem feeFir7b9n500k25 : exactWidth 7 500 41881 25 75 = true := by decide +kernel

theorem priceFir7b9n500k25 : hitToll ⟨500, 574, 25, 10, 16113, 91881, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b7n500k26 : exactWidth 7 500 40006 26 75 = true := by decide +kernel

theorem priceFir7b7n500k26 : hitToll ⟨500, 574, 26, 8, 16226, 92006, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeFir8b9n500k26 : exactWidth 8 500 41515 26 75 = true := by decide +kernel

theorem priceFir8b9n500k26 : hitToll ⟨500, 574, 26, 10, 16226, 93515, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b7n500k27 : exactWidth 7 500 38129 27 75 = true := by decide +kernel

theorem priceFir7b7n500k27 : hitToll ⟨500, 574, 27, 8, 16609, 92129, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeFir8b9n500k27 : exactWidth 8 500 39643 27 75 = true := by decide +kernel

theorem priceFir8b9n500k27 : hitToll ⟨500, 574, 27, 10, 16609, 93643, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b7n500k28 : exactWidth 7 500 36248 28 75 = true := by decide +kernel

theorem priceFir7b7n500k28 : hitToll ⟨500, 574, 28, 8, 16721, 92248, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem feeFir8b9n500k28 : exactWidth 8 500 37762 28 75 = true := by decide +kernel

theorem priceFir8b9n500k28 : hitToll ⟨500, 574, 28, 10, 16721, 93762, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b8n500k29 : exactWidth 7 500 34372 29 75 = true := by decide +kernel

theorem priceFir7b8n500k29 : hitToll ⟨500, 574, 29, 9, 17089, 92372, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem feeFir9b9n500k29 : exactWidth 9 500 37327 29 75 = true := by decide +kernel

theorem priceFir9b9n500k29 : hitToll ⟨500, 574, 29, 10, 17089, 95327, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b8n500k30 : exactWidth 7 500 32499 30 75 = true := by decide +kernel

theorem priceFir7b8n500k30 : hitToll ⟨500, 574, 30, 9, 17256, 92499, true⟩ 30 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

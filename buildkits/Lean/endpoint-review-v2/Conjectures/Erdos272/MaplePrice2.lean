module

public import Conjectures.Erdos272.WillowCell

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

theorem feeMaple6b6n371k20 : exactWidth 6 371 37249 20 2 = true := by decide +kernel

theorem priceMaple6b6n371k20 : hitToll ⟨371, 372, 20, 7, 17874, 91158, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMaple7b7n371k20 : exactWidth 7 371 39363 20 2 = true := by decide +kernel

theorem priceMaple7b7n371k20 : hitToll ⟨371, 372, 20, 8, 17874, 93272, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMaple6b6n373k20 : exactWidth 6 373 37139 20 4 = true := by decide +kernel

theorem priceMaple6b6n373k20 : hitToll ⟨373, 376, 20, 7, 17832, 90759, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMaple7b7n373k20 : exactWidth 7 373 39245 20 4 = true := by decide +kernel

theorem priceMaple7b7n373k20 : hitToll ⟨373, 376, 20, 8, 17832, 92865, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMaple6b6n377k20 : exactWidth 6 377 37731 20 8 = true := by decide +kernel

theorem priceMaple6b6n377k20 : hitToll ⟨377, 384, 20, 7, 17712, 90782, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMaple7b7n377k20 : exactWidth 7 377 39807 20 8 = true := by decide +kernel

theorem priceMaple7b7n377k20 : hitToll ⟨377, 384, 20, 8, 17712, 92858, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMaple6b7n385k20 : exactWidth 6 385 38672 20 15 = true := by decide +kernel

theorem priceMaple6b7n385k20 : hitToll ⟨385, 399, 20, 8, 17506, 90621, true⟩ 20 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

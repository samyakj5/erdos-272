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

theorem feeMaple6b7n385k18 : exactWidth 6 385 43590 18 15 = true := by decide +kernel

theorem priceMaple6b7n385k18 : hitToll ⟨385, 399, 18, 8, 16349, 90344, true⟩ 18 := by
  unfold hitToll
  decide +kernel

theorem feeMaple6b6n369k19 : exactWidth 6 369 39605 19 8 = true := by decide +kernel

theorem priceMaple6b6n369k19 : hitToll ⟨369, 376, 19, 7, 17716, 91096, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeMaple7b7n369k19 : exactWidth 7 369 41720 19 8 = true := by decide +kernel

theorem priceMaple7b7n369k19 : hitToll ⟨369, 376, 19, 8, 17716, 93211, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeMaple6b6n377k19 : exactWidth 6 377 40223 19 8 = true := by decide +kernel

theorem priceMaple6b6n377k19 : hitToll ⟨377, 384, 19, 7, 17331, 90621, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeMaple7b7n377k19 : exactWidth 7 377 42299 19 8 = true := by decide +kernel

theorem priceMaple7b7n377k19 : hitToll ⟨377, 384, 19, 8, 17331, 92697, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeMaple6b7n385k19 : exactWidth 6 385 41128 19 15 = true := by decide +kernel

theorem priceMaple6b7n385k19 : hitToll ⟨385, 399, 19, 8, 17138, 90479, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeMaple6b6n369k20 : exactWidth 6 369 37049 20 1 = true := by decide +kernel

theorem priceMaple6b6n369k20 : hitToll ⟨369, 369, 20, 7, 17981, 91250, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMaple7b7n369k20 : orbitCheck 7 369 39225 20 12 31 = true := by decide +kernel

theorem priceMaple7b7n369k20 : hitToll ⟨369, 369, 20, 8, 17981, 93426, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMaple6b6n370k20 : exactWidth 6 370 37397 20 1 = true := by decide +kernel

theorem priceMaple6b6n370k20 : hitToll ⟨370, 370, 20, 7, 17922, 91452, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMaple7b7n370k20 : exactWidth 7 370 39510 20 1 = true := by decide +kernel

theorem priceMaple7b7n370k20 : hitToll ⟨370, 370, 20, 8, 17922, 93565, true⟩ 20 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

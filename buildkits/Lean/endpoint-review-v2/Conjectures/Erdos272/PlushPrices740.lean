module

public import Conjectures.Erdos272.PlushLone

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

theorem WorstPoint.saved740 : savedWidth 13 740 94500 60 = true := by decide +kernel

theorem pricePear740k2 : hitToll ⟨740, 799, 8, 5, 9404, 83500, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem pricePear740k21 : hitToll ⟨740, 799, 17, 10, 9797, 83500, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem pricePear740k22 : hitToll ⟨740, 775, 9, 5, 10298, 83500, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem pricePear776k22 : hitToll ⟨776, 799, 9, 5, 9774, 83500, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem pricePear740k25 : hitToll ⟨740, 775, 2, 1, 11726, 83500, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem pricePear776k25 : hitToll ⟨776, 799, 2, 1, 11139, 83500, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem pricePear740k32 : hitToll ⟨740, 799, 2, 1, 12879, 83500, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem pricePear740k39 : hitToll ⟨740, 799, 2, 1, 13938, 83500, true⟩ 46 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k21 : hitToll ⟨740, 799, 8, 5, 9797, 94500, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k22 : hitToll ⟨740, 799, 8, 5, 9943, 94500, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k23 : hitToll ⟨740, 799, 8, 5, 10263, 94500, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k24 : hitToll ⟨740, 799, 8, 5, 10420, 94500, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k25 : hitToll ⟨740, 799, 8, 5, 10761, 94500, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k26 : hitToll ⟨740, 775, 8, 5, 10720, 94500, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem priceOak776k26 : hitToll ⟨776, 799, 8, 5, 10176, 94500, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k27 : hitToll ⟨740, 799, 8, 5, 11114, 94500, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k28 : hitToll ⟨740, 799, 8, 5, 11559, 94500, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k31 : hitToll ⟨740, 799, 8, 5, 12576, 94500, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k37 : hitToll ⟨740, 799, 8, 5, 13402, 94500, true⟩ 42 := by
  unfold hitToll
  decide +kernel

theorem priceOak740k43 : hitToll ⟨740, 799, 8, 5, 13938, 94500, true⟩ 46 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

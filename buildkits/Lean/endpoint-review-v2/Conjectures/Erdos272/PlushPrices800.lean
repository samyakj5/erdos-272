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

theorem WorstPoint.saved800 : savedWidth 14 800 94700 50 = true := by decide +kernel

theorem pricePear800k2 : hitToll ⟨800, 849, 3, 2, 8647, 83500, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem pricePear800k21 : hitToll ⟨800, 849, 8, 5, 9147, 83500, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem pricePear800k23 : hitToll ⟨800, 849, 17, 10, 9443, 83500, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem pricePear800k24 : hitToll ⟨800, 849, 9, 5, 9980, 83500, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem pricePear800k27 : hitToll ⟨800, 849, 2, 1, 11524, 83500, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem pricePear800k36 : hitToll ⟨800, 849, 2, 1, 13011, 83500, true⟩ 47 := by
  unfold hitToll
  decide +kernel

theorem priceOak800k22 : hitToll ⟨800, 849, 3, 2, 9147, 94700, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem priceOak800k23 : hitToll ⟨800, 849, 3, 2, 9443, 94700, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem priceOak800k24 : hitToll ⟨800, 849, 3, 2, 9587, 94700, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem priceOak800k25 : hitToll ⟨800, 849, 3, 2, 9904, 94700, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem priceOak800k26 : hitToll ⟨800, 849, 3, 2, 9980, 94700, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem priceOak800k27 : hitToll ⟨800, 849, 3, 2, 10305, 94700, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem priceOak800k29 : hitToll ⟨800, 849, 3, 2, 11030, 94700, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem priceOak800k33 : hitToll ⟨800, 849, 3, 2, 12054, 94700, true⟩ 39 := by
  unfold hitToll
  decide +kernel

theorem priceOak800k40 : hitToll ⟨800, 849, 3, 2, 13011, 94700, true⟩ 47 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

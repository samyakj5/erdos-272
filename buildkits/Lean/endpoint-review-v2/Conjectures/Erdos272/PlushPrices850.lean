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

theorem pricePear850k2 : hitToll ⟨850, 899, 7, 5, 8130, 83500, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem pricePear850k21 : hitToll ⟨850, 899, 8, 5, 8879, 83500, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem pricePear850k24 : hitToll ⟨850, 899, 9, 5, 9385, 83500, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem pricePear850k27 : hitToll ⟨850, 899, 2, 1, 10845, 83500, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem pricePear850k36 : hitToll ⟨850, 899, 2, 1, 12483, 83500, true⟩ 49 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k20 : hitToll ⟨850, 899, 7, 5, 8471, 94400, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k22 : hitToll ⟨850, 899, 7, 5, 8600, 94400, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k23 : hitToll ⟨850, 899, 7, 5, 8879, 94400, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k24 : hitToll ⟨850, 885, 7, 5, 8978, 94400, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem priceOak886k24 : hitToll ⟨886, 899, 7, 5, 8524, 94400, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k25 : hitToll ⟨850, 899, 7, 5, 9315, 94400, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k26 : hitToll ⟨850, 899, 7, 5, 9385, 94400, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k27 : hitToll ⟨850, 899, 7, 5, 9694, 94400, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k29 : hitToll ⟨850, 899, 7, 5, 10379, 94400, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k33 : hitToll ⟨850, 899, 7, 5, 11351, 94400, true⟩ 39 := by
  unfold hitToll
  decide +kernel

theorem priceOak850k40 : hitToll ⟨850, 899, 7, 5, 12483, 94400, true⟩ 49 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

module

public import Conjectures.Erdos272.AcornMiddle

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

theorem WorstPoint.saved690 : savedWidth 13 690 95000 50 = true := by decide +kernel

theorem WorstPoint.savedLow690 : savedWidth 6 690 88000 50 = true := by decide +kernel

theorem priceLemon690k10 : hitToll ⟨690, 739, 8, 5, 10037, 88000, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem priceLemon690k21 : hitToll ⟨690, 739, 17, 10, 10455, 88000, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem priceLemon690k22 : hitToll ⟨690, 706, 9, 5, 10942, 88000, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem priceLemon707k22 : hitToll ⟨707, 739, 9, 5, 10761, 88000, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem priceLemon690k25 : hitToll ⟨690, 739, 2, 1, 11573, 88000, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem priceLemon690k27 : hitToll ⟨690, 739, 2, 1, 11946, 88000, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem priceLemon690k29 : hitToll ⟨690, 739, 2, 1, 12650, 88000, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem priceLemon690k32 : hitToll ⟨690, 739, 2, 1, 13728, 88000, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem priceLemon690k39 : hitToll ⟨690, 739, 2, 1, 14596, 88000, true⟩ 44 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k21 : hitToll ⟨690, 739, 8, 5, 10455, 95000, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k22 : hitToll ⟨690, 739, 8, 5, 10613, 95000, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k23 : hitToll ⟨690, 706, 8, 5, 10778, 95000, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem priceHazel707k23 : hitToll ⟨707, 739, 8, 5, 10599, 95000, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k24 : hitToll ⟨690, 725, 8, 5, 11039, 95000, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem priceHazel726k24 : hitToll ⟨726, 739, 8, 5, 10384, 95000, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k25 : hitToll ⟨690, 700, 8, 5, 11250, 95000, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem priceHazel701k25 : hitToll ⟨701, 717, 8, 5, 11124, 95000, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem priceHazel718k25 : hitToll ⟨718, 739, 8, 5, 10890, 95000, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k26 : hitToll ⟨690, 713, 8, 5, 11418, 95000, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem priceHazel714k26 : hitToll ⟨714, 739, 8, 5, 11057, 95000, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k27 : hitToll ⟨690, 725, 8, 5, 11778, 95000, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem priceHazel726k27 : hitToll ⟨726, 739, 8, 5, 11089, 95000, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k28 : hitToll ⟨690, 696, 8, 5, 12072, 95000, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem priceHazel697k28 : hitToll ⟨697, 739, 8, 5, 12172, 95000, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k31 : hitToll ⟨690, 739, 8, 5, 13421, 95000, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k37 : hitToll ⟨690, 739, 8, 5, 14282, 95000, true⟩ 42 := by
  unfold hitToll
  decide +kernel

theorem priceHazel690k43 : hitToll ⟨690, 739, 8, 5, 14596, 95000, true⟩ 44 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

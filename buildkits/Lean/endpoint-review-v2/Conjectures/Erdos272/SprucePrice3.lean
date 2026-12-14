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

theorem feeSpruce6b6n500k38 : exactWidth 6 500 16064 38 5 = true := by decide +kernel

theorem priceSpruce6b6n500k38 : hitToll ⟨500, 504, 38, 7, 18280, 76064, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce7b7n500k38 : exactWidth 7 500 17663 38 5 = true := by decide +kernel

theorem priceSpruce7b7n500k38 : hitToll ⟨500, 504, 38, 8, 18280, 77663, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce8b8n500k38 : exactWidth 8 500 19177 38 19 = true := by decide +kernel

theorem priceSpruce8b8n500k38 : hitToll ⟨500, 518, 38, 9, 18468, 79177, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce9b9n500k38 : exactWidth 9 500 20618 38 19 = true := by decide +kernel

theorem priceSpruce9b9n500k38 : hitToll ⟨500, 518, 38, 10, 18468, 80618, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce10b11n500k38 : exactWidth 10 500 21994 38 38 = true := by decide +kernel

theorem priceSpruce10b11n500k38 : hitToll ⟨500, 537, 38, 12, 18701, 81994, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b3n505k38 : exactWidth 3 505 10526 38 5 = true := by decide +kernel

theorem priceSpruce3b3n505k38 : hitToll ⟨505, 509, 38, 4, 18142, 70526, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce4b5n505k38 : exactWidth 4 505 12685 38 5 = true := by decide +kernel

theorem priceSpruce4b5n505k38 : hitToll ⟨505, 509, 38, 6, 18142, 72685, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n505k38 : exactWidth 6 505 16230 38 5 = true := by decide +kernel

theorem priceSpruce6b6n505k38 : hitToll ⟨505, 509, 38, 7, 18142, 76230, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce7b7n505k38 : exactWidth 7 505 17820 38 5 = true := by decide +kernel

theorem priceSpruce7b7n505k38 : hitToll ⟨505, 509, 38, 8, 18142, 77820, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b4n510k38 : exactWidth 3 510 11587 38 9 = true := by decide +kernel

theorem priceSpruce3b4n510k38 : hitToll ⟨510, 518, 38, 5, 18007, 71587, true⟩ 38 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

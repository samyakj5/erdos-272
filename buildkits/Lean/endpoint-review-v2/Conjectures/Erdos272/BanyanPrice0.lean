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

theorem feeMangrove6b6n575k10 : exactWidth 6 575 70976 10 57 = true := by decide +kernel

theorem priceMangrove6b6n575k10 : hitToll ⟨575, 631, 10, 7, 7507, 88368, true⟩ 10 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b6n575k11 : exactWidth 6 575 69279 11 57 = true := by decide +kernel

theorem priceMangrove6b6n575k11 : hitToll ⟨575, 631, 11, 7, 8267, 88410, true⟩ 11 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b7n575k12 : exactWidth 6 575 67585 12 57 = true := by decide +kernel

theorem priceMangrove6b7n575k12 : hitToll ⟨575, 631, 12, 8, 8629, 88455, true⟩ 12 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n575k13 : exactWidth 6 575 65894 13 57 = true := by decide +kernel

theorem priceMangrove6b8n575k13 : hitToll ⟨575, 631, 13, 9, 9372, 88503, true⟩ 13 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n575k14 : exactWidth 6 575 64206 14 57 = true := by decide +kernel

theorem priceMangrove6b8n575k14 : hitToll ⟨575, 631, 14, 9, 9684, 88554, true⟩ 14 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n575k15 : exactWidth 6 575 62521 15 57 = true := by decide +kernel

theorem priceMangrove6b9n575k15 : hitToll ⟨575, 631, 15, 10, 10330, 88608, true⟩ 15 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n575k16 : exactWidth 6 575 60839 16 57 = true := by decide +kernel

theorem priceMangrove6b9n575k16 : hitToll ⟨575, 631, 16, 10, 10585, 88666, true⟩ 16 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n575k17 : exactWidth 6 575 59160 17 57 = true := by decide +kernel

theorem priceMangrove6b9n575k17 : hitToll ⟨575, 631, 17, 10, 11068, 88726, true⟩ 17 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n575k18 : exactWidth 6 575 57484 18 57 = true := by decide +kernel

theorem priceMangrove6b9n575k18 : hitToll ⟨575, 631, 18, 10, 11325, 88789, true⟩ 18 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n575k19 : exactWidth 6 575 55811 19 57 = true := by decide +kernel

theorem priceMangrove6b9n575k19 : hitToll ⟨575, 631, 19, 10, 11875, 88855, true⟩ 19 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

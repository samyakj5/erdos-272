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

theorem feeMangrove6b9n575k20 : exactWidth 6 575 54141 20 57 = true := by decide +kernel

theorem priceMangrove6b9n575k20 : hitToll ⟨575, 631, 20, 10, 12139, 88924, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b10n575k21 : exactWidth 6 575 52474 21 57 = true := by decide +kernel

theorem priceMangrove6b10n575k21 : hitToll ⟨575, 631, 21, 11, 12635, 88996, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b10n575k22 : exactWidth 6 575 50810 22 57 = true := by decide +kernel

theorem priceMangrove6b10n575k22 : hitToll ⟨575, 631, 22, 11, 12824, 89071, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n575k23 : exactWidth 6 575 49149 23 57 = true := by decide +kernel

theorem priceMangrove6b8n575k23 : hitToll ⟨575, 631, 23, 9, 13226, 89149, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove9b11n575k23 : exactWidth 9 575 53160 23 57 = true := by decide +kernel

theorem priceMangrove9b11n575k23 : hitToll ⟨575, 631, 23, 12, 13226, 93160, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n575k24 : exactWidth 6 575 47491 24 57 = true := by decide +kernel

theorem priceMangrove6b8n575k24 : hitToll ⟨575, 631, 24, 9, 13424, 89231, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove9b11n575k24 : exactWidth 9 575 51502 24 57 = true := by decide +kernel

theorem priceMangrove9b11n575k24 : hitToll ⟨575, 631, 24, 12, 13424, 93242, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b6n575k25 : exactWidth 6 575 45836 25 15 = true := by decide +kernel

theorem priceMangrove6b6n575k25 : hitToll ⟨575, 589, 25, 7, 13504, 89315, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove7b11n575k25 : exactWidth 7 575 47238 25 15 = true := by decide +kernel

theorem priceMangrove7b11n575k25 : hitToll ⟨575, 589, 25, 12, 13504, 90717, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove12b12n575k25 : exactWidth 12 575 53365 25 15 = true := by decide +kernel

theorem priceMangrove12b12n575k25 : hitToll ⟨575, 589, 25, 13, 13504, 96844, true⟩ 25 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

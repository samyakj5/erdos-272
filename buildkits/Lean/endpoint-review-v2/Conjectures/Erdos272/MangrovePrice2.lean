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

theorem feeMangrove6b11n632k24 : exactWidth 6 632 51303 24 29 = true := by decide +kernel

theorem priceMangrove6b11n632k24 : hitToll ⟨632, 660, 24, 12, 11985, 89278, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove12b13n632k24 : exactWidth 12 632 58222 24 29 = true := by decide +kernel

theorem priceMangrove12b13n632k24 : hitToll ⟨632, 660, 24, 14, 11985, 96197, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n661k24 : exactWidth 6 661 52551 24 29 = true := by decide +kernel

theorem priceMangrove6b8n661k24 : hitToll ⟨661, 689, 24, 9, 11479, 88860, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove9b13n661k24 : exactWidth 9 661 56082 24 29 = true := by decide +kernel

theorem priceMangrove9b13n661k24 : hitToll ⟨661, 689, 24, 14, 11479, 92391, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n632k25 : exactWidth 6 632 49788 25 15 = true := by decide +kernel

theorem priceMangrove6b9n632k25 : hitToll ⟨632, 646, 25, 10, 12297, 89345, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove10b13n632k25 : exactWidth 10 632 54586 25 15 = true := by decide +kernel

theorem priceMangrove10b13n632k25 : hitToll ⟨632, 646, 25, 14, 12297, 94143, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove14b14n632k25 : exactWidth 14 632 58658 25 15 = true := by decide +kernel

theorem priceMangrove14b14n632k25 : hitToll ⟨632, 646, 25, 15, 12297, 98215, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b11n647k25 : exactWidth 6 647 50591 25 14 = true := by decide +kernel

theorem priceMangrove6b11n647k25 : hitToll ⟨647, 660, 25, 12, 11996, 89231, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove12b14n647k25 : exactWidth 12 647 57349 25 14 = true := by decide +kernel

theorem priceMangrove12b14n647k25 : hitToll ⟨647, 660, 25, 15, 11996, 95989, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b12n661k25 : exactWidth 6 661 51098 25 29 = true := by decide +kernel

theorem priceMangrove6b12n661k25 : hitToll ⟨661, 689, 25, 13, 11860, 88920, true⟩ 25 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

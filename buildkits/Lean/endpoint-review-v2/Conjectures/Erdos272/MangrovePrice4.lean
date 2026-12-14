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

theorem feeMangrove18b18n632k29 : exactWidth 18 632 55990 29 29 = true := by decide +kernel

theorem priceMangrove18b18n632k29 : hitToll ⟨632, 660, 29, 19, 13163, 101877, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b7n632k29 : exactWidth 6 632 43754 29 58 = true := by decide +kernel

theorem priceMangrove6b7n632k29 : hitToll ⟨632, 689, 29, 8, 13378, 89641, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove8b16n632k29 : exactWidth 8 632 46257 29 58 = true := by decide +kernel

theorem priceMangrove8b16n632k29 : hitToll ⟨632, 689, 29, 17, 13378, 92144, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove18b18n661k29 : exactWidth 18 661 57125 29 29 = true := by decide +kernel

theorem priceMangrove18b18n661k29 : hitToll ⟨661, 689, 29, 19, 12616, 100998, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b13n632k30 : exactWidth 6 632 42251 30 58 = true := by decide +kernel

theorem priceMangrove6b13n632k30 : hitToll ⟨632, 689, 30, 14, 13506, 89720, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove14b18n632k30 : exactWidth 14 632 51121 30 58 = true := by decide +kernel

theorem priceMangrove14b18n632k30 : hitToll ⟨632, 689, 30, 19, 13506, 98590, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n632k31 : exactWidth 6 632 40751 31 58 = true := by decide +kernel

theorem priceMangrove6b8n632k31 : hitToll ⟨632, 689, 31, 9, 13845, 89802, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove9b19n632k31 : exactWidth 9 632 44424 31 58 = true := by decide +kernel

theorem priceMangrove9b19n632k31 : hitToll ⟨632, 689, 31, 20, 13845, 93475, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b19n632k32 : exactWidth 6 632 39254 32 58 = true := by decide +kernel

theorem priceMangrove6b19n632k32 : hitToll ⟨632, 689, 32, 20, 13988, 89887, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b20n632k33 : exactWidth 6 632 37759 33 58 = true := by decide +kernel

theorem priceMangrove6b20n632k33 : hitToll ⟨632, 689, 33, 21, 14261, 89975, true⟩ 33 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

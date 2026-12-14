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

theorem feeMangrove12b14n575k29 : exactWidth 12 575 46775 29 57 = true := by decide +kernel

theorem priceMangrove12b14n575k29 : hitToll ⟨575, 631, 29, 15, 14721, 97210, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b10n575k30 : exactWidth 6 575 37606 30 29 = true := by decide +kernel

theorem priceMangrove6b10n575k30 : hitToll ⟨575, 603, 30, 11, 14618, 89780, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove11b16n575k30 : exactWidth 11 575 44013 30 29 = true := by decide +kernel

theorem priceMangrove11b16n575k30 : hitToll ⟨575, 603, 30, 17, 14618, 96187, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove17b18n575k30 : exactWidth 17 575 49989 30 57 = true := by decide +kernel

theorem priceMangrove17b18n575k30 : hitToll ⟨575, 631, 30, 19, 14864, 102163, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b7n604k30 : exactWidth 6 604 40403 30 28 = true := by decide +kernel

theorem priceMangrove6b7n604k30 : hitToll ⟨604, 631, 30, 8, 13932, 90072, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove8b16n604k30 : exactWidth 8 604 43009 30 28 = true := by decide +kernel

theorem priceMangrove8b16n604k30 : hitToll ⟨604, 631, 30, 17, 13932, 92678, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b6n575k31 : exactWidth 6 575 35969 31 57 = true := by decide +kernel

theorem priceMangrove6b6n575k31 : hitToll ⟨575, 631, 31, 7, 15237, 89883, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove7b11n575k31 : exactWidth 7 575 37371 31 57 = true := by decide +kernel

theorem priceMangrove7b11n575k31 : hitToll ⟨575, 631, 31, 12, 15237, 91285, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove12b19n575k31 : exactWidth 12 575 43498 31 57 = true := by decide +kernel

theorem priceMangrove12b19n575k31 : hitToll ⟨575, 631, 31, 20, 15237, 97412, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n575k32 : exactWidth 6 575 34335 32 57 = true := by decide +kernel

theorem priceMangrove6b8n575k32 : hitToll ⟨575, 631, 32, 9, 15396, 89988, true⟩ 32 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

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

theorem feeMangrove6b6n632k10 : exactWidth 6 632 72774 10 58 = true := by decide +kernel

theorem priceMangrove6b6n632k10 : hitToll ⟨632, 689, 10, 7, 6800, 88597, true⟩ 10 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b6n632k11 : exactWidth 6 632 71224 11 58 = true := by decide +kernel

theorem priceMangrove6b6n632k11 : hitToll ⟨632, 689, 11, 7, 7492, 88630, true⟩ 11 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b7n632k12 : exactWidth 6 632 69676 12 58 = true := by decide +kernel

theorem priceMangrove6b7n632k12 : hitToll ⟨632, 689, 12, 8, 7821, 88664, true⟩ 12 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n632k13 : exactWidth 6 632 68132 13 58 = true := by decide +kernel

theorem priceMangrove6b8n632k13 : hitToll ⟨632, 689, 13, 9, 8496, 88702, true⟩ 13 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n632k14 : exactWidth 6 632 66589 14 58 = true := by decide +kernel

theorem priceMangrove6b8n632k14 : hitToll ⟨632, 689, 14, 9, 8778, 88741, true⟩ 14 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n632k15 : exactWidth 6 632 65049 15 58 = true := by decide +kernel

theorem priceMangrove6b9n632k15 : hitToll ⟨632, 689, 15, 10, 9365, 88784, true⟩ 15 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n632k16 : exactWidth 6 632 63512 16 58 = true := by decide +kernel

theorem priceMangrove6b9n632k16 : hitToll ⟨632, 689, 16, 10, 9598, 88829, true⟩ 16 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b10n632k17 : exactWidth 6 632 61977 17 58 = true := by decide +kernel

theorem priceMangrove6b10n632k17 : hitToll ⟨632, 689, 17, 11, 10038, 88876, true⟩ 17 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b11n632k18 : exactWidth 6 632 60445 18 58 = true := by decide +kernel

theorem priceMangrove6b11n632k18 : hitToll ⟨632, 689, 18, 12, 10272, 88927, true⟩ 18 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b11n632k19 : exactWidth 6 632 58915 19 58 = true := by decide +kernel

theorem priceMangrove6b11n632k19 : hitToll ⟨632, 689, 19, 12, 10774, 88979, true⟩ 19 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

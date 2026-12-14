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

theorem feeMangrove13b14n661k25 : exactWidth 13 661 58723 25 29 = true := by decide +kernel

theorem priceMangrove13b14n661k25 : hitToll ⟨661, 689, 25, 15, 11860, 96545, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b11n632k26 : exactWidth 6 632 48276 26 29 = true := by decide +kernel

theorem priceMangrove6b11n632k26 : hitToll ⟨632, 660, 26, 12, 12470, 89416, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove12b14n632k26 : exactWidth 12 632 55195 26 29 = true := by decide +kernel

theorem priceMangrove12b14n632k26 : hitToll ⟨632, 660, 26, 15, 12470, 96335, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n661k26 : exactWidth 6 661 49647 26 29 = true := by decide +kernel

theorem priceMangrove6b9n661k26 : hitToll ⟨661, 689, 26, 10, 11948, 88982, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove10b14n661k26 : exactWidth 10 661 54262 26 29 = true := by decide +kernel

theorem priceMangrove10b14n661k26 : hitToll ⟨661, 689, 26, 15, 11948, 93597, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n632k27 : exactWidth 6 632 46766 27 58 = true := by decide +kernel

theorem priceMangrove6b9n632k27 : hitToll ⟨632, 689, 27, 10, 12997, 89488, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove10b13n632k27 : exactWidth 10 632 51564 27 58 = true := by decide +kernel

theorem priceMangrove10b13n632k27 : hitToll ⟨632, 689, 27, 14, 12997, 94286, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove14b15n632k27 : exactWidth 14 632 55636 27 58 = true := by decide +kernel

theorem priceMangrove14b15n632k27 : hitToll ⟨632, 689, 27, 16, 12997, 98358, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b10n632k28 : exactWidth 6 632 45258 28 58 = true := by decide +kernel

theorem priceMangrove6b10n632k28 : hitToll ⟨632, 689, 28, 11, 13089, 89562, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove11b15n632k28 : exactWidth 11 632 51138 28 58 = true := by decide +kernel

theorem priceMangrove11b15n632k28 : hitToll ⟨632, 689, 28, 16, 13089, 95442, true⟩ 28 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

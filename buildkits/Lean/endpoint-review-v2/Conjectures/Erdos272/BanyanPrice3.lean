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

theorem feeMangrove11b12n575k27 : exactWidth 11 575 48942 27 29 = true := by decide +kernel

theorem priceMangrove11b12n575k27 : hitToll ⟨575, 603, 27, 13, 14066, 95899, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove13b13n575k27 : exactWidth 13 575 51137 27 29 = true := by decide +kernel

theorem priceMangrove13b13n575k27 : hitToll ⟨575, 603, 27, 14, 14066, 98094, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n604k27 : exactWidth 6 604 45116 27 28 = true := by decide +kernel

theorem priceMangrove6b9n604k27 : hitToll ⟨604, 631, 27, 10, 13409, 89818, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove10b13n604k27 : exactWidth 10 604 50108 27 28 = true := by decide +kernel

theorem priceMangrove10b13n604k27 : hitToll ⟨604, 631, 27, 14, 13409, 94810, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b10n575k28 : exactWidth 6 575 40889 28 29 = true := by decide +kernel

theorem priceMangrove6b10n575k28 : hitToll ⟨575, 603, 28, 11, 14158, 89585, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove11b13n575k28 : exactWidth 11 575 47296 28 29 = true := by decide +kernel

theorem priceMangrove11b13n575k28 : hitToll ⟨575, 603, 28, 14, 14158, 95992, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b7n604k28 : exactWidth 6 604 43542 28 28 = true := by decide +kernel

theorem priceMangrove6b7n604k28 : hitToll ⟨604, 631, 28, 8, 13499, 89900, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove8b13n604k28 : exactWidth 8 604 46148 28 28 = true := by decide +kernel

theorem priceMangrove8b13n604k28 : hitToll ⟨604, 631, 28, 14, 13499, 92506, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b6n575k29 : exactWidth 6 575 39246 29 57 = true := by decide +kernel

theorem priceMangrove6b6n575k29 : hitToll ⟨575, 631, 29, 7, 14721, 89681, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove7b11n575k29 : exactWidth 7 575 40648 29 57 = true := by decide +kernel

theorem priceMangrove7b11n575k29 : hitToll ⟨575, 631, 29, 12, 14721, 91083, true⟩ 29 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

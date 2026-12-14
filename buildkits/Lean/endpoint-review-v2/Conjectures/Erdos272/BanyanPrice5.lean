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

theorem feeMangrove9b19n575k32 : exactWidth 9 575 38346 32 57 = true := by decide +kernel

theorem priceMangrove9b19n575k32 : hitToll ⟨575, 631, 32, 20, 15396, 93999, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b20n575k33 : exactWidth 6 575 32704 33 57 = true := by decide +kernel

theorem priceMangrove6b20n575k33 : hitToll ⟨575, 631, 33, 21, 15690, 90096, true⟩ 33 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b21n575k34 : exactWidth 6 575 31076 34 57 = true := by decide +kernel

theorem priceMangrove6b21n575k34 : hitToll ⟨575, 631, 34, 22, 15795, 90207, true⟩ 34 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b21n575k35 : exactWidth 6 575 29451 35 57 = true := by decide +kernel

theorem priceMangrove6b21n575k35 : hitToll ⟨575, 631, 35, 22, 16049, 89451, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b22n575k36 : exactWidth 6 575 27829 36 57 = true := by decide +kernel

theorem priceMangrove6b22n575k36 : hitToll ⟨575, 631, 36, 23, 16128, 87829, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b23n579k37 : exactWidth 6 579 27013 37 53 = true := by decide +kernel

theorem priceMangrove6b23n579k37 : hitToll ⟨579, 631, 37, 24, 16255, 87013, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b23n594k38 : exactWidth 6 594 26886 38 38 = true := by decide +kernel

theorem priceMangrove6b23n594k38 : hitToll ⟨594, 631, 38, 24, 15831, 86886, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b24n610k39 : exactWidth 6 610 26818 39 22 = true := by decide +kernel

theorem priceMangrove6b24n610k39 : hitToll ⟨610, 631, 39, 25, 15531, 86818, true⟩ 39 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b24n625k40 : exactWidth 6 625 26505 40 7 = true := by decide +kernel

theorem priceMangrove6b24n625k40 : hitToll ⟨625, 631, 40, 25, 15129, 86505, true⟩ 40 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

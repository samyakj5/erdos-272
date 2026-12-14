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

theorem feeMangrove6b21n632k34 : exactWidth 6 632 36266 34 58 = true := by decide +kernel

theorem priceMangrove6b21n632k34 : hitToll ⟨632, 689, 34, 22, 14361, 90064, true⟩ 34 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b21n632k35 : exactWidth 6 632 34776 35 58 = true := by decide +kernel

theorem priceMangrove6b21n632k35 : hitToll ⟨632, 689, 35, 22, 14605, 90156, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b22n632k36 : exactWidth 6 632 33289 36 58 = true := by decide +kernel

theorem priceMangrove6b22n632k36 : hitToll ⟨632, 689, 36, 23, 14682, 90252, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b23n632k37 : exactWidth 6 632 31804 37 58 = true := by decide +kernel

theorem priceMangrove6b23n632k37 : hitToll ⟨632, 689, 37, 24, 14920, 90349, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b23n632k38 : exactWidth 6 632 30322 38 58 = true := by decide +kernel

theorem priceMangrove6b23n632k38 : hitToll ⟨632, 689, 38, 24, 15020, 90322, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b24n632k39 : exactWidth 6 632 28842 39 58 = true := by decide +kernel

theorem priceMangrove6b24n632k39 : hitToll ⟨632, 689, 39, 25, 15242, 88842, true⟩ 39 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b24n632k40 : exactWidth 6 632 27364 40 58 = true := by decide +kernel

theorem priceMangrove6b24n632k40 : hitToll ⟨632, 689, 40, 25, 15314, 87364, true⟩ 40 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b25n646k41 : exactWidth 6 646 27248 41 44 = true := by decide +kernel

theorem priceMangrove6b25n646k41 : hitToll ⟨646, 689, 41, 26, 15104, 87248, true⟩ 41 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b26n662k42 : exactWidth 6 662 27317 42 28 = true := by decide +kernel

theorem priceMangrove6b26n662k42 : hitToll ⟨662, 689, 42, 27, 14725, 87317, true⟩ 42 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b26n678k43 : exactWidth 6 678 27382 43 12 = true := by decide +kernel

theorem priceMangrove6b26n678k43 : hitToll ⟨678, 689, 43, 27, 14510, 87382, true⟩ 43 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

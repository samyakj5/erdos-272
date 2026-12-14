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

theorem feeThorn5b5n594k38 : exactWidth 5 594 25444 38 38 = true := by decide +kernel

theorem priceThorn5b5n594k38 : hitToll ⟨594, 631, 38, 6, 15831, 85444, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b9n575k39 : exactWidth 5 575 21490 39 35 = true := by decide +kernel

theorem priceThorn5b9n575k39 : hitToll ⟨575, 609, 39, 10, 16533, 81490, true⟩ 39 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n610k39 : exactWidth 5 610 25413 39 22 = true := by decide +kernel

theorem priceThorn5b5n610k39 : hitToll ⟨610, 631, 39, 6, 15531, 85413, true⟩ 39 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n575k40 : exactWidth 5 575 19880 40 50 = true := by decide +kernel

theorem priceThorn5b5n575k40 : hitToll ⟨575, 624, 40, 6, 16732, 79880, true⟩ 40 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n625k40 : exactWidth 5 625 25126 40 7 = true := by decide +kernel

theorem priceThorn5b5n625k40 : hitToll ⟨625, 631, 40, 6, 15129, 85126, true⟩ 40 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

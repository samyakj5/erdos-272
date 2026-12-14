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

theorem feeThorn5b5n575k30 : exactWidth 5 575 36115 30 57 = true := by decide +kernel

theorem priceThorn5b5n575k30 : hitToll ⟨575, 631, 30, 6, 14864, 88289, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n575k31 : exactWidth 5 575 34478 31 57 = true := by decide +kernel

theorem priceThorn5b5n575k31 : hitToll ⟨575, 631, 31, 6, 15237, 88392, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n575k32 : exactWidth 5 575 32844 32 57 = true := by decide +kernel

theorem priceThorn5b5n575k32 : hitToll ⟨575, 631, 32, 6, 15396, 88497, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n575k33 : exactWidth 5 575 31213 33 57 = true := by decide +kernel

theorem priceThorn5b5n575k33 : hitToll ⟨575, 631, 33, 6, 15690, 88605, true⟩ 33 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n575k34 : exactWidth 5 575 29585 34 57 = true := by decide +kernel

theorem priceThorn5b5n575k34 : hitToll ⟨575, 631, 34, 6, 15795, 88716, true⟩ 34 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n575k35 : exactWidth 5 575 27960 35 57 = true := by decide +kernel

theorem priceThorn5b5n575k35 : hitToll ⟨575, 631, 35, 6, 16049, 87960, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n575k36 : exactWidth 5 575 26338 36 57 = true := by decide +kernel

theorem priceThorn5b5n575k36 : hitToll ⟨575, 631, 36, 6, 16128, 86338, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b24n575k37 : exactWidth 5 575 24719 37 4 = true := by decide +kernel

theorem priceThorn5b24n575k37 : hitToll ⟨575, 578, 37, 25, 15922, 84719, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b5n579k37 : exactWidth 5 579 25532 37 53 = true := by decide +kernel

theorem priceThorn5b5n579k37 : hitToll ⟨579, 631, 37, 6, 16255, 85532, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeThorn5b14n575k38 : exactWidth 5 575 23103 38 19 = true := by decide +kernel

theorem priceThorn5b14n575k38 : hitToll ⟨575, 593, 38, 15, 16144, 83103, true⟩ 38 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

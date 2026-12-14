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

theorem feeFir7b7n500k15 : exactWidth 7 500 60840 15 75 = true := by decide +kernel

theorem priceFir7b7n500k15 : hitToll ⟨500, 574, 15, 8, 12051, 90840, true⟩ 15 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b7n500k16 : exactWidth 7 500 58926 16 75 = true := by decide +kernel

theorem priceFir7b7n500k16 : hitToll ⟨500, 574, 16, 8, 12343, 90926, true⟩ 16 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b8n500k17 : exactWidth 7 500 57016 17 75 = true := by decide +kernel

theorem priceFir7b8n500k17 : hitToll ⟨500, 574, 17, 9, 12895, 91016, true⟩ 17 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b8n500k18 : exactWidth 7 500 55111 18 75 = true := by decide +kernel

theorem priceFir7b8n500k18 : hitToll ⟨500, 574, 18, 9, 13195, 91111, true⟩ 18 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n500k19 : exactWidth 7 500 53209 19 75 = true := by decide +kernel

theorem priceFir7b9n500k19 : hitToll ⟨500, 574, 19, 10, 13823, 91209, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n500k20 : exactWidth 7 500 51311 20 75 = true := by decide +kernel

theorem priceFir7b9n500k20 : hitToll ⟨500, 574, 20, 10, 14134, 91311, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n500k21 : exactWidth 7 500 49417 21 75 = true := by decide +kernel

theorem priceFir7b9n500k21 : hitToll ⟨500, 574, 21, 10, 14706, 91417, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n500k22 : exactWidth 7 500 47527 22 75 = true := by decide +kernel

theorem priceFir7b9n500k22 : hitToll ⟨500, 574, 22, 10, 14918, 91527, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n500k23 : exactWidth 7 500 45641 23 75 = true := by decide +kernel

theorem priceFir7b9n500k23 : hitToll ⟨500, 574, 23, 10, 15379, 91641, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n500k24 : exactWidth 7 500 43759 24 75 = true := by decide +kernel

theorem priceFir7b9n500k24 : hitToll ⟨500, 574, 24, 10, 15615, 91759, true⟩ 24 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

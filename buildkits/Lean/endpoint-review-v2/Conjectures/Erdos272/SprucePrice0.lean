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

theorem feeSpruce6b6n500k13 : exactWidth 6 500 63088 13 75 = true := by decide +kernel

theorem priceSpruce6b6n500k13 : hitToll ⟨500, 574, 13, 7, 10941, 89088, true⟩ 13 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k14 : exactWidth 6 500 61167 14 75 = true := by decide +kernel

theorem priceSpruce6b6n500k14 : hitToll ⟨500, 574, 14, 7, 11309, 89167, true⟩ 14 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k15 : exactWidth 6 500 59250 15 75 = true := by decide +kernel

theorem priceSpruce6b6n500k15 : hitToll ⟨500, 574, 15, 7, 12051, 89250, true⟩ 15 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k16 : exactWidth 6 500 57336 16 75 = true := by decide +kernel

theorem priceSpruce6b6n500k16 : hitToll ⟨500, 574, 16, 7, 12343, 89336, true⟩ 16 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k17 : exactWidth 6 500 55426 17 75 = true := by decide +kernel

theorem priceSpruce6b6n500k17 : hitToll ⟨500, 574, 17, 7, 12895, 89426, true⟩ 17 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k18 : exactWidth 6 500 53521 18 75 = true := by decide +kernel

theorem priceSpruce6b6n500k18 : hitToll ⟨500, 574, 18, 7, 13195, 89521, true⟩ 18 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k19 : exactWidth 6 500 51619 19 75 = true := by decide +kernel

theorem priceSpruce6b6n500k19 : hitToll ⟨500, 574, 19, 7, 13823, 89619, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k20 : exactWidth 6 500 49721 20 75 = true := by decide +kernel

theorem priceSpruce6b6n500k20 : hitToll ⟨500, 574, 20, 7, 14134, 89721, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k21 : exactWidth 6 500 47827 21 75 = true := by decide +kernel

theorem priceSpruce6b6n500k21 : hitToll ⟨500, 574, 21, 7, 14706, 89827, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k22 : exactWidth 6 500 45937 22 75 = true := by decide +kernel

theorem priceSpruce6b6n500k22 : hitToll ⟨500, 574, 22, 7, 14918, 89937, true⟩ 22 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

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

theorem feeSpruce5b6n500k33 : exactWidth 5 500 23601 33 75 = true := by decide +kernel

theorem priceSpruce5b6n500k33 : hitToll ⟨500, 574, 33, 7, 18175, 83601, true⟩ 33 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b6n500k34 : exactWidth 3 500 17707 34 75 = true := by decide +kernel

theorem priceSpruce3b6n500k34 : hitToll ⟨500, 574, 34, 7, 18294, 77707, true⟩ 34 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b3n500k35 : exactWidth 3 500 15854 35 75 = true := by decide +kernel

theorem priceSpruce3b3n500k35 : hitToll ⟨500, 574, 35, 4, 18596, 75854, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce4b6n500k35 : exactWidth 4 500 18026 35 75 = true := by decide +kernel

theorem priceSpruce4b6n500k35 : hitToll ⟨500, 574, 35, 7, 18596, 78026, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b4n500k36 : exactWidth 3 500 14005 36 75 = true := by decide +kernel

theorem priceSpruce3b4n500k36 : hitToll ⟨500, 574, 36, 5, 18697, 74005, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce5b6n500k36 : exactWidth 5 500 18043 36 75 = true := by decide +kernel

theorem priceSpruce5b6n500k36 : hitToll ⟨500, 574, 36, 7, 18697, 78043, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b5n500k37 : exactWidth 3 500 12161 37 75 = true := by decide +kernel

theorem priceSpruce3b5n500k37 : hitToll ⟨500, 574, 37, 6, 18999, 72161, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k37 : exactWidth 6 500 17905 37 75 = true := by decide +kernel

theorem priceSpruce6b6n500k37 : hitToll ⟨500, 574, 37, 7, 18999, 77905, true⟩ 37 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b3n500k38 : exactWidth 3 500 10320 38 5 = true := by decide +kernel

theorem priceSpruce3b3n500k38 : hitToll ⟨500, 504, 38, 4, 18280, 70320, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce4b5n500k38 : exactWidth 4 500 12492 38 5 = true := by decide +kernel

theorem priceSpruce4b5n500k38 : hitToll ⟨500, 504, 38, 6, 18280, 72492, true⟩ 38 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

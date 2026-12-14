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

theorem feeSpruce6b6n500k23 : exactWidth 6 500 44051 23 75 = true := by decide +kernel

theorem priceSpruce6b6n500k23 : hitToll ⟨500, 574, 23, 7, 15379, 90051, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k24 : exactWidth 6 500 42169 24 75 = true := by decide +kernel

theorem priceSpruce6b6n500k24 : hitToll ⟨500, 574, 24, 7, 15615, 90169, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b6n500k25 : exactWidth 6 500 40291 25 75 = true := by decide +kernel

theorem priceSpruce6b6n500k25 : hitToll ⟨500, 574, 25, 7, 16113, 90291, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce5b6n500k26 : exactWidth 5 500 36709 26 75 = true := by decide +kernel

theorem priceSpruce5b6n500k26 : hitToll ⟨500, 574, 26, 7, 16226, 88709, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce5b6n500k27 : exactWidth 5 500 34824 27 75 = true := by decide +kernel

theorem priceSpruce5b6n500k27 : hitToll ⟨500, 574, 27, 7, 16609, 88824, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce5b6n500k28 : exactWidth 5 500 32944 28 75 = true := by decide +kernel

theorem priceSpruce5b6n500k28 : hitToll ⟨500, 574, 28, 7, 16721, 88944, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce5b6n500k29 : exactWidth 5 500 31067 29 75 = true := by decide +kernel

theorem priceSpruce5b6n500k29 : hitToll ⟨500, 574, 29, 7, 17089, 89067, true⟩ 29 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce5b6n500k30 : exactWidth 5 500 29195 30 75 = true := by decide +kernel

theorem priceSpruce5b6n500k30 : hitToll ⟨500, 574, 30, 7, 17256, 89195, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce5b6n500k31 : exactWidth 5 500 27326 31 75 = true := by decide +kernel

theorem priceSpruce5b6n500k31 : hitToll ⟨500, 574, 31, 7, 17669, 87326, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce5b6n500k32 : exactWidth 5 500 25462 32 75 = true := by decide +kernel

theorem priceSpruce5b6n500k32 : hitToll ⟨500, 574, 32, 7, 17845, 85462, true⟩ 32 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

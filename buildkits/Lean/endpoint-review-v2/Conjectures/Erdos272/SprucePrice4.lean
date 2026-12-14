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

theorem feeSpruce5b6n510k38 : exactWidth 5 510 15551 38 9 = true := by decide +kernel

theorem priceSpruce5b6n510k38 : hitToll ⟨510, 518, 38, 7, 18007, 75551, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce7b7n510k38 : exactWidth 7 510 18789 38 9 = true := by decide +kernel

theorem priceSpruce7b7n510k38 : hitToll ⟨510, 518, 38, 8, 18007, 78789, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b5n519k38 : exactWidth 3 519 12967 38 19 = true := by decide +kernel

theorem priceSpruce3b5n519k38 : hitToll ⟨519, 537, 38, 6, 17833, 72967, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce6b7n519k38 : exactWidth 6 519 18499 38 19 = true := by decide +kernel

theorem priceSpruce6b7n519k38 : hitToll ⟨519, 537, 38, 8, 17833, 78499, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce8b9n519k38 : exactWidth 8 519 21502 38 19 = true := by decide +kernel

theorem priceSpruce8b9n519k38 : hitToll ⟨519, 537, 38, 10, 17833, 81502, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b6n538k38 : exactWidth 3 538 15276 38 37 = true := by decide +kernel

theorem priceSpruce3b6n538k38 : hitToll ⟨538, 574, 38, 7, 17411, 75276, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce7b11n538k38 : exactWidth 7 538 22105 38 37 = true := by decide +kernel

theorem priceSpruce7b11n538k38 : hitToll ⟨538, 574, 38, 12, 17411, 82105, true⟩ 38 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b4n500k39 : exactWidth 3 500 8484 39 75 = true := by decide +kernel

theorem priceSpruce3b4n500k39 : hitToll ⟨500, 574, 39, 5, 19392, 68484, true⟩ 39 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce5b5n500k39 : exactWidth 5 500 12521 39 75 = true := by decide +kernel

theorem priceSpruce5b5n500k39 : hitToll ⟨500, 574, 39, 6, 19392, 72521, true⟩ 39 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b4n507k40 : exactWidth 3 507 7557 40 68 = true := by decide +kernel

theorem priceSpruce3b4n507k40 : hitToll ⟨507, 574, 40, 5, 19144, 67557, true⟩ 40 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

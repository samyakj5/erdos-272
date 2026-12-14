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

theorem feeFir7b8n500k34 : exactWidth 7 500 25049 34 19 = true := by decide +kernel

theorem priceFir7b8n500k34 : hitToll ⟨500, 518, 34, 9, 17661, 85049, true⟩ 34 := by
  unfold hitToll
  decide +kernel

theorem feeFir9b9n500k34 : exactWidth 9 500 28004 34 19 = true := by decide +kernel

theorem priceFir9b9n500k34 : hitToll ⟨500, 518, 34, 10, 17661, 88004, true⟩ 34 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n519k34 : exactWidth 7 519 27165 34 19 = true := by decide +kernel

theorem priceFir7b9n519k34 : hitToll ⟨519, 537, 34, 10, 17039, 87165, true⟩ 34 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n538k34 : exactWidth 7 538 28987 34 37 = true := by decide +kernel

theorem priceFir7b9n538k34 : hitToll ⟨538, 574, 34, 10, 16643, 88987, true⟩ 34 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b8n500k35 : exactWidth 7 500 23197 35 19 = true := by decide +kernel

theorem priceFir7b8n500k35 : hitToll ⟨500, 518, 35, 9, 17961, 83197, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem feeFir9b9n500k35 : exactWidth 9 500 26152 35 19 = true := by decide +kernel

theorem priceFir9b9n500k35 : hitToll ⟨500, 518, 35, 10, 17961, 86152, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n519k35 : exactWidth 7 519 25378 35 19 = true := by decide +kernel

theorem priceFir7b9n519k35 : hitToll ⟨519, 537, 35, 10, 17330, 85378, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b9n538k35 : exactWidth 7 538 27261 35 37 = true := by decide +kernel

theorem priceFir7b9n538k35 : hitToll ⟨538, 574, 35, 10, 16922, 87261, true⟩ 35 := by
  unfold hitToll
  decide +kernel

theorem feeFir7b8n500k36 : exactWidth 7 500 21348 36 19 = true := by decide +kernel

theorem priceFir7b8n500k36 : hitToll ⟨500, 518, 36, 9, 18060, 81348, true⟩ 36 := by
  unfold hitToll
  decide +kernel

theorem feeFir9b9n500k36 : exactWidth 9 500 24303 36 19 = true := by decide +kernel

theorem priceFir9b9n500k36 : hitToll ⟨500, 518, 36, 10, 18060, 84303, true⟩ 36 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

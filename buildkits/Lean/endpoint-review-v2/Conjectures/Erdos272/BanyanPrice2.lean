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

theorem feeMangrove6b8n590k25 : exactWidth 6 590 47415 25 14 = true := by decide +kernel

theorem priceMangrove6b8n590k25 : hitToll ⟨590, 603, 25, 9, 13158, 89788, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove9b12n590k25 : exactWidth 9 590 51326 25 14 = true := by decide +kernel

theorem priceMangrove9b12n590k25 : hitToll ⟨590, 603, 25, 13, 13158, 93699, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b8n604k25 : exactWidth 6 604 48271 25 28 = true := by decide +kernel

theorem priceMangrove6b8n604k25 : hitToll ⟨604, 631, 25, 9, 12980, 89662, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove9b12n604k25 : exactWidth 9 604 52095 25 28 = true := by decide +kernel

theorem priceMangrove9b12n604k25 : hitToll ⟨604, 631, 25, 13, 12980, 93486, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b6n575k26 : exactWidth 6 575 44184 26 29 = true := by decide +kernel

theorem priceMangrove6b6n575k26 : hitToll ⟨575, 603, 26, 7, 13722, 89402, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove7b11n575k26 : exactWidth 7 575 45586 26 29 = true := by decide +kernel

theorem priceMangrove7b11n575k26 : hitToll ⟨575, 603, 26, 12, 13722, 90804, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove12b12n575k26 : exactWidth 12 575 51713 26 29 = true := by decide +kernel

theorem priceMangrove12b12n575k26 : hitToll ⟨575, 603, 26, 13, 13722, 96931, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b7n604k26 : exactWidth 6 604 46692 26 28 = true := by decide +kernel

theorem priceMangrove6b7n604k26 : hitToll ⟨604, 631, 26, 8, 13076, 89739, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove8b12n604k26 : exactWidth 8 604 49298 26 28 = true := by decide +kernel

theorem priceMangrove8b12n604k26 : hitToll ⟨604, 631, 26, 13, 13076, 92345, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b10n575k27 : exactWidth 6 575 42535 27 29 = true := by decide +kernel

theorem priceMangrove6b10n575k27 : hitToll ⟨575, 603, 27, 11, 14066, 89492, true⟩ 27 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

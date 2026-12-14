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

theorem feeMangrove6b9n632k20 : exactWidth 6 632 57388 20 58 = true := by decide +kernel

theorem priceMangrove6b9n632k20 : hitToll ⟨632, 689, 20, 10, 11015, 89034, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove10b12n632k20 : exactWidth 10 632 62186 20 58 = true := by decide +kernel

theorem priceMangrove10b12n632k20 : hitToll ⟨632, 689, 20, 13, 11015, 93832, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b11n632k21 : exactWidth 6 632 55863 21 58 = true := by decide +kernel

theorem priceMangrove6b11n632k21 : hitToll ⟨632, 689, 21, 12, 11474, 89091, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b7n632k22 : exactWidth 6 632 54340 22 58 = true := by decide +kernel

theorem priceMangrove6b7n632k22 : hitToll ⟨632, 689, 22, 8, 11642, 89151, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove8b12n632k22 : exactWidth 8 632 56843 22 58 = true := by decide +kernel

theorem priceMangrove8b12n632k22 : hitToll ⟨632, 689, 22, 13, 11642, 91654, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b6n632k23 : exactWidth 6 632 52820 23 29 = true := by decide +kernel

theorem priceMangrove6b6n632k23 : hitToll ⟨632, 660, 23, 7, 11808, 89213, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove7b12n632k23 : exactWidth 7 632 54103 23 29 = true := by decide +kernel

theorem priceMangrove7b12n632k23 : hitToll ⟨632, 660, 23, 13, 11808, 90496, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove13b13n632k23 : exactWidth 13 632 60737 23 29 = true := by decide +kernel

theorem priceMangrove13b13n632k23 : hitToll ⟨632, 660, 23, 14, 11808, 97130, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove6b9n661k23 : exactWidth 6 661 54007 23 29 = true := by decide +kernel

theorem priceMangrove6b9n661k23 : hitToll ⟨661, 689, 23, 10, 11311, 88803, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem feeMangrove10b13n661k23 : exactWidth 10 661 58622 23 29 = true := by decide +kernel

theorem priceMangrove10b13n661k23 : hitToll ⟨661, 689, 23, 14, 11311, 93418, true⟩ 23 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

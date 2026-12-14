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

theorem feeCypress6b8n450k21 : exactWidth 6 450 43204 21 50 = true := by decide +kernel

theorem priceCypress6b8n450k21 : hitToll ⟨450, 499, 21, 9, 16074, 89871, true⟩ 21 := by
  unfold hitToll
  decide +kernel

theorem feeCypress5b5n450k22 : exactWidth 5 450 39211 22 50 = true := by decide +kernel

theorem priceCypress5b5n450k22 : hitToll ⟨450, 499, 22, 6, 16306, 88100, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b8n450k22 : exactWidth 6 450 41099 22 50 = true := by decide +kernel

theorem priceCypress6b8n450k22 : hitToll ⟨450, 499, 22, 9, 16306, 89988, true⟩ 22 := by
  unfold hitToll
  decide +kernel

theorem feeCypress5b5n450k23 : exactWidth 5 450 37112 23 50 = true := by decide +kernel

theorem priceCypress5b5n450k23 : hitToll ⟨450, 499, 23, 6, 16814, 88224, true⟩ 23 := by
  unfold hitToll
  decide +kernel

theorem feeCypress5b5n450k24 : exactWidth 5 450 35018 24 50 = true := by decide +kernel

theorem priceCypress5b5n450k24 : hitToll ⟨450, 499, 24, 6, 17061, 88352, true⟩ 24 := by
  unfold hitToll
  decide +kernel

theorem feeCypress5b5n450k25 : exactWidth 5 450 32928 25 50 = true := by decide +kernel

theorem priceCypress5b5n450k25 : hitToll ⟨450, 499, 25, 6, 17604, 88484, true⟩ 25 := by
  unfold hitToll
  decide +kernel

theorem feeCypress5b5n450k26 : exactWidth 5 450 30844 26 50 = true := by decide +kernel

theorem priceCypress5b5n450k26 : hitToll ⟨450, 499, 26, 6, 17732, 88622, true⟩ 26 := by
  unfold hitToll
  decide +kernel

theorem feeCypress5b5n450k27 : exactWidth 5 450 28764 27 50 = true := by decide +kernel

theorem priceCypress5b5n450k27 : hitToll ⟨450, 499, 27, 6, 18152, 88764, true⟩ 27 := by
  unfold hitToll
  decide +kernel

theorem feeCypress5b5n450k28 : exactWidth 5 450 26689 28 50 = true := by decide +kernel

theorem priceCypress5b5n450k28 : hitToll ⟨450, 499, 28, 6, 18276, 86689, true⟩ 28 := by
  unfold hitToll
  decide +kernel

theorem feeCypress4b5n450k29 : exactWidth 4 450 22551 29 50 = true := by decide +kernel

theorem priceCypress4b5n450k29 : hitToll ⟨450, 499, 29, 6, 18675, 82551, true⟩ 29 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

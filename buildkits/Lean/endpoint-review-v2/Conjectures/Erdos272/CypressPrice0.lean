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

theorem feeCypress6b6n450k13 : exactWidth 6 450 60214 13 50 = true := by decide +kernel

theorem priceCypress6b6n450k13 : hitToll ⟨450, 499, 13, 7, 11956, 89103, true⟩ 13 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b6n450k14 : exactWidth 6 450 58071 14 50 = true := by decide +kernel

theorem priceCypress6b6n450k14 : hitToll ⟨450, 499, 14, 7, 12354, 89183, true⟩ 14 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b7n450k15 : exactWidth 6 450 55932 15 50 = true := by decide +kernel

theorem priceCypress6b7n450k15 : hitToll ⟨450, 499, 15, 8, 13168, 89266, true⟩ 15 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b7n450k16 : exactWidth 6 450 53798 16 50 = true := by decide +kernel

theorem priceCypress6b7n450k16 : hitToll ⟨450, 499, 16, 8, 13490, 89354, true⟩ 16 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b8n450k17 : exactWidth 6 450 51670 17 50 = true := by decide +kernel

theorem priceCypress6b8n450k17 : hitToll ⟨450, 499, 17, 9, 14098, 89448, true⟩ 17 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b8n450k18 : exactWidth 6 450 49546 18 50 = true := by decide +kernel

theorem priceCypress6b8n450k18 : hitToll ⟨450, 499, 18, 9, 14421, 89546, true⟩ 18 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b8n450k19 : exactWidth 6 450 47427 19 4 = true := by decide +kernel

theorem priceCypress6b8n450k19 : hitToll ⟨450, 453, 19, 9, 14570, 89650, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeCypress9b9n450k19 : exactWidth 9 450 52454 19 4 = true := by decide +kernel

theorem priceCypress9b9n450k19 : hitToll ⟨450, 453, 19, 10, 14570, 94677, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b7n454k19 : exactWidth 6 454 48476 19 3 = true := by decide +kernel

theorem priceCypress6b7n454k19 : hitToll ⟨454, 456, 19, 8, 14403, 90327, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeCypress8b9n454k19 : exactWidth 8 454 51878 19 3 = true := by decide +kernel

theorem priceCypress8b9n454k19 : hitToll ⟨454, 456, 19, 10, 14403, 93729, true⟩ 19 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

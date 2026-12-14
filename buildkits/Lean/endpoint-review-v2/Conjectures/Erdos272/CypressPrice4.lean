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

theorem feeCypress4b5n450k30 : exactWidth 4 450 20486 30 50 = true := by decide +kernel

theorem priceCypress4b5n450k30 : hitToll ⟨450, 499, 30, 6, 18846, 80486, true⟩ 30 := by
  unfold hitToll
  decide +kernel

theorem feeCypress4b5n450k31 : exactWidth 4 450 18426 31 50 = true := by decide +kernel

theorem priceCypress4b5n450k31 : hitToll ⟨450, 499, 31, 6, 19312, 78426, true⟩ 31 := by
  unfold hitToll
  decide +kernel

theorem feeCypress4b5n450k32 : exactWidth 4 450 16371 32 50 = true := by decide +kernel

theorem priceCypress4b5n450k32 : hitToll ⟨450, 499, 32, 6, 19500, 76371, true⟩ 32 := by
  unfold hitToll
  decide +kernel

theorem feeCypress4b5n450k33 : exactWidth 4 450 14321 33 50 = true := by decide +kernel

theorem priceCypress4b5n450k33 : hitToll ⟨450, 499, 33, 6, 19861, 74321, true⟩ 33 := by
  unfold hitToll
  decide +kernel

theorem feeCypress4b4n450k34 : exactWidth 4 450 12276 34 50 = true := by decide +kernel

theorem priceCypress4b4n450k34 : hitToll ⟨450, 499, 34, 5, 19998, 72276, true⟩ 34 := by
  unfold hitToll
  decide +kernel

theorem feeCypress5b5n450k34 : exactWidth 5 450 14344 34 50 = true := by decide +kernel

theorem priceCypress5b5n450k34 : hitToll ⟨450, 499, 34, 6, 19998, 74344, true⟩ 34 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

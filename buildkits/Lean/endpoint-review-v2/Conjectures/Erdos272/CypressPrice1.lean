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

theorem feeCypress6b8n457k19 : exactWidth 6 457 47977 19 6 = true := by decide +kernel

theorem priceCypress6b8n457k19 : hitToll ⟨457, 462, 19, 9, 14346, 89553, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeCypress9b9n457k19 : exactWidth 9 457 52941 19 6 = true := by decide +kernel

theorem priceCypress9b9n457k19 : hitToll ⟨457, 462, 19, 10, 14346, 94517, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b7n463k19 : exactWidth 6 463 48566 19 12 = true := by decide +kernel

theorem priceCypress6b7n463k19 : hitToll ⟨463, 474, 19, 8, 14246, 89603, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeCypress8b9n463k19 : exactWidth 8 463 51922 19 12 = true := by decide +kernel

theorem priceCypress8b9n463k19 : hitToll ⟨463, 474, 19, 10, 14246, 92959, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b6n475k19 : exactWidth 6 475 49737 19 25 = true := by decide +kernel

theorem priceCypress6b6n475k19 : hitToll ⟨475, 499, 19, 7, 14040, 89737, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeCypress7b9n475k19 : exactWidth 7 475 51402 19 25 = true := by decide +kernel

theorem priceCypress7b9n475k19 : hitToll ⟨475, 499, 19, 10, 14040, 91402, true⟩ 19 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b8n450k20 : exactWidth 6 450 46397 20 1 = true := by decide +kernel

theorem priceCypress6b8n450k20 : hitToll ⟨450, 450, 20, 9, 14815, 90842, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress9b9n450k20 : exactWidth 9 450 51402 20 1 = true := by decide +kernel

theorem priceCypress9b9n450k20 : hitToll ⟨450, 450, 20, 10, 14815, 95847, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b8n451k20 : exactWidth 6 451 45313 20 1 = true := by decide +kernel

theorem priceCypress6b8n451k20 : hitToll ⟨451, 451, 20, 9, 14822, 89659, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress9b9n451k20 : exactWidth 9 451 50340 20 1 = true := by decide +kernel

theorem priceCypress9b9n451k20 : hitToll ⟨451, 451, 20, 10, 14822, 94686, true⟩ 20 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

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

theorem feeCypress6b8n452k20 : exactWidth 6 452 45949 20 2 = true := by decide +kernel

theorem priceCypress6b8n452k20 : hitToll ⟨452, 453, 20, 9, 14787, 90197, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress9b9n452k20 : exactWidth 9 452 50943 20 2 = true := by decide +kernel

theorem priceCypress9b9n452k20 : hitToll ⟨452, 453, 20, 10, 14787, 95191, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b8n454k20 : exactWidth 6 454 46375 20 3 = true := by decide +kernel

theorem priceCypress6b8n454k20 : hitToll ⟨454, 456, 20, 9, 14707, 90428, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress9b9n454k20 : exactWidth 9 454 51347 20 3 = true := by decide +kernel

theorem priceCypress9b9n454k20 : hitToll ⟨454, 456, 20, 10, 14707, 95400, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b8n457k20 : exactWidth 6 457 45889 20 6 = true := by decide +kernel

theorem priceCypress6b8n457k20 : hitToll ⟨457, 462, 20, 9, 14662, 89653, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress9b9n457k20 : exactWidth 9 457 50853 20 6 = true := by decide +kernel

theorem priceCypress9b9n457k20 : hitToll ⟨457, 462, 20, 10, 14662, 94617, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b7n463k20 : exactWidth 6 463 46505 20 12 = true := by decide +kernel

theorem priceCypress6b7n463k20 : hitToll ⟨463, 474, 20, 8, 14558, 89702, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress8b9n463k20 : exactWidth 8 463 49860 20 12 = true := by decide +kernel

theorem priceCypress8b9n463k20 : hitToll ⟨463, 474, 20, 10, 14558, 93057, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress6b6n475k20 : exactWidth 6 475 47748 20 25 = true := by decide +kernel

theorem priceCypress6b6n475k20 : hitToll ⟨475, 499, 20, 7, 14350, 89854, true⟩ 20 := by
  unfold hitToll
  decide +kernel

theorem feeCypress7b9n475k20 : exactWidth 7 475 49414 20 25 = true := by decide +kernel

theorem priceCypress7b9n475k20 : hitToll ⟨475, 499, 20, 10, 14350, 91520, true⟩ 20 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

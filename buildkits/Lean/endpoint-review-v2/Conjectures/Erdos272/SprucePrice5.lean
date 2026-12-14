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

theorem feeSpruce3b4n519k41 : exactWidth 3 519 7662 41 56 = true := by decide +kernel

theorem priceSpruce3b4n519k41 : hitToll ⟨519, 574, 41, 5, 18841, 67662, true⟩ 41 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b4n532k42 : exactWidth 3 532 7616 42 43 = true := by decide +kernel

theorem priceSpruce3b4n532k42 : hitToll ⟨532, 574, 42, 5, 18367, 67616, true⟩ 42 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b4n545k43 : exactWidth 3 545 7842 43 30 = true := by decide +kernel

theorem priceSpruce3b4n545k43 : hitToll ⟨545, 574, 43, 5, 18089, 67842, true⟩ 43 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b4n557k44 : exactWidth 3 557 7950 44 18 = true := by decide +kernel

theorem priceSpruce3b4n557k44 : hitToll ⟨557, 574, 44, 5, 17702, 67950, true⟩ 44 := by
  unfold hitToll
  decide +kernel

theorem feeSpruce3b4n570k45 : exactWidth 3 570 7969 45 5 = true := by decide +kernel

theorem priceSpruce3b4n570k45 : hitToll ⟨570, 574, 45, 5, 17417, 67969, true⟩ 45 := by
  unfold hitToll
  decide +kernel

end
end Conjectures.Erdos272

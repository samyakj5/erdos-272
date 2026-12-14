module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n632k20 : Mid.Policy := ⟨632, 689, 20, 10, 11015, 89034, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n632k20_20 : Covers policyMangrove6b9n632k20 20 20 := by
  refine ⟨[(43878,1,2),
    (40594,2,4),
    (30688,2,6),
    (27543,2,6),
    (20847,2,9),
    (16483,3,9),
    (8365,3,14),
    (0,3,21)],?_⟩
  decide +kernel

theorem tableMangrove6b9n632k20 : Table policyMangrove6b9n632k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n632k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

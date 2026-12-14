module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 594 through 631 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n594k38 : Mid.Policy := ⟨594, 631, 38, 6, 15831, 85444, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n594k38_38 : Covers policyThorn5b5n594k38 38 38 := by
  refine ⟨[(1493,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n594k38 : Table policyThorn5b5n594k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n594k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

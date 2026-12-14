module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 625 through 631 with witness sizes from 40 to 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n625k40 : Mid.Policy := ⟨625, 631, 40, 6, 15129, 85126, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n625k40_40 : Covers policyThorn5b5n625k40 40 40 := by
  refine ⟨[(474,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n625k40 : Table policyThorn5b5n625k40 40 40 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n625k40_40⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

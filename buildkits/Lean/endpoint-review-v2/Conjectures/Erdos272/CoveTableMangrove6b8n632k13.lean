module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n632k13 : Mid.Policy := ⟨632, 689, 13, 9, 8496, 88702, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n632k13_13 : Covers policyMangrove6b8n632k13 13 13 := by
  refine ⟨[(9400,1,2),
    (2222,2,14),
    (0,2,14)],?_⟩
  decide +kernel

theorem tableMangrove6b8n632k13 : Table policyMangrove6b8n632k13 13 13 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n632k13_13⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

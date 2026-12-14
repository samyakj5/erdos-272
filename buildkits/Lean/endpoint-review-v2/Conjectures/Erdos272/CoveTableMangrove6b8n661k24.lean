module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 661 through 689 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n661k24 : Mid.Policy := ⟨661, 689, 24, 9, 11479, 88860, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n661k24_24 : Covers policyMangrove6b8n661k24 24 24 := by
  refine ⟨[(21580,1,2),
    (18912,2,4),
    (9884,2,6),
    (7997,2,6),
    (1628,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b8n661k24 : Table policyMangrove6b8n661k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n661k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

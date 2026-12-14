module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n575k24 : Mid.Policy := ⟨575, 631, 24, 9, 13424, 89231, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n575k24_24 : Covers policyMangrove6b8n575k24 24 24 := by
  refine ⟨[(37727,1,2),
    (32640,2,4),
    (23519,2,6),
    (21770,2,6),
    (16289,2,9),
    (11401,3,9),
    (4183,3,14),
    (0,2,14)],?_⟩
  decide +kernel

theorem tableMangrove6b8n575k24 : Table policyMangrove6b8n575k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n575k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

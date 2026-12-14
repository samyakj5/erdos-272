module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 590 through 603 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n590k25 : Mid.Policy := ⟨590, 603, 25, 9, 13158, 89788, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n590k25_25 : Covers policyMangrove6b8n590k25 25 25 := by
  refine ⟨[(35636,1,2),
    (29576,2,4),
    (20592,2,6),
    (17473,3,6),
    (9718,3,9),
    (1641,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b8n590k25 : Table policyMangrove6b8n590k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n590k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

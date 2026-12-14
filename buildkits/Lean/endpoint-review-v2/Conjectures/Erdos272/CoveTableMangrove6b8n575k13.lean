module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n575k13 : Mid.Policy := ⟨575, 631, 13, 9, 9372, 88503, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n575k13_13 : Covers policyMangrove6b8n575k13 13 13 := by
  refine ⟨[(19324,1,2),
    (15382,2,14),
    (8025,2,21),
    (1919,2,21),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableMangrove6b8n575k13 : Table policyMangrove6b8n575k13 13 13 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n575k13_13⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

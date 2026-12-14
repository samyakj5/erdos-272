module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear800k23 : Mid.Policy := ⟨800, 849, 17, 10, 9443, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear800k23_23 : Covers policyPear800k23 23 23 := by
  refine ⟨[(125250,1,1),
    (85402,2,1),
    (63279,2,998),
    (42277,3,998),
    (29258,4,998),
    (21802,4,998),
    (14984,5,998),
    (8552,5,998),
    (0,3,0)],?_⟩
  decide +kernel

theorem tablePear800k23 : Table policyPear800k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cPear800k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

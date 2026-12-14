module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n575k17 : Mid.Policy := ⟨575, 631, 17, 10, 11068, 88726, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n575k17_17 : Covers policyMangrove6b9n575k17 17 17 := by
  refine ⟨[(52145,1,1),
    (27011,2,998),
    (17083,2,998),
    (4247,3,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b9n575k17 : Table policyMangrove6b9n575k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n575k17_17⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

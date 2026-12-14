module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 400 through 449 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLinden6b7n400k17 : Mid.Policy := ⟨400, 449, 17, 8, 15890, 89940, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLinden6b7n400k17_17 : Covers policyLinden6b7n400k17 17 17 := by
  refine ⟨[(42560,1,1),
    (28171,2,998),
    (22291,2,998),
    (17468,2,998),
    (12461,3,998),
    (7082,3,998),
    (285,3,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableLinden6b7n400k17 : Table policyLinden6b7n400k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLinden6b7n400k17_17⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 400 through 449 with witness sizes from 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLinden6b7n400k15 : Mid.Policy := ⟨400, 449, 15, 8, 14853, 89710, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLinden6b7n400k15_15 : Covers policyLinden6b7n400k15 15 15 := by
  refine ⟨[(37790,1,1),
    (25550,2,998),
    (19115,2,998),
    (13686,2,998),
    (10680,2,998),
    (6578,2,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableLinden6b7n400k15 : Table policyLinden6b7n400k15 15 15 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLinden6b7n400k15_15⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

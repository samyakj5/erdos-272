module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 400 through 449 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLinden6b7n400k18 : Mid.Policy := ⟨400, 449, 18, 8, 16258, 90065, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLinden6b7n400k18_18 : Covers policyLinden6b7n400k18 18 18 := by
  refine ⟨[(44935,1,1),
    (29944,2,998),
    (24246,2,998),
    (19625,2,998),
    (14604,3,998),
    (11267,3,998),
    (5316,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableLinden6b7n400k18 : Table policyLinden6b7n400k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLinden6b7n400k18_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

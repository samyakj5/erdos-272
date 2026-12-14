module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 400 through 449 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLinden6b7n400k20 : Mid.Policy := ⟨400, 449, 20, 8, 17394, 90332, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLinden6b7n400k20_20 : Covers policyLinden6b7n400k20 20 20 := by
  refine ⟨[(49668,1,1),
    (33451,2,998),
    (28088,2,998),
    (24007,2,998),
    (19152,3,998),
    (16402,3,998),
    (13267,3,998),
    (9445,3,998),
    (6441,3,998),
    (2144,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableLinden6b7n400k20 : Table policyLinden6b7n400k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLinden6b7n400k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

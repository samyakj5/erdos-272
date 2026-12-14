module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 400 through 449 with witness sizes from 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLinden6b6n400k13 : Mid.Policy := ⟨400, 449, 13, 7, 13491, 89505, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLinden6b6n400k13_13 : Covers policyLinden6b6n400k13 13 13 := by
  refine ⟨[(5495,1,2),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableLinden6b6n400k13 : Table policyLinden6b6n400k13 13 13 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLinden6b6n400k13_13⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

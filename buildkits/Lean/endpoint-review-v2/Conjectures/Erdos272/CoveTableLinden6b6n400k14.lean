module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 400 through 449 with witness sizes from 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLinden6b6n400k14 : Mid.Policy := ⟨400, 449, 14, 7, 13940, 89604, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLinden6b6n400k14_14 : Covers policyLinden6b6n400k14 14 14 := by
  refine ⟨[(7896,1,2),
    (4899,2,14),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableLinden6b6n400k14 : Table policyLinden6b6n400k14 14 14 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLinden6b6n400k14_14⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

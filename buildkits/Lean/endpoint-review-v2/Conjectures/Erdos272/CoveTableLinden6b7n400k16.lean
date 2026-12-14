module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 400 through 449 with witness sizes from 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLinden6b7n400k16 : Mid.Policy := ⟨400, 449, 16, 8, 15210, 89822, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLinden6b7n400k16_16 : Covers policyLinden6b7n400k16 16 16 := by
  refine ⟨[(40178,1,1),
    (26777,2,998),
    (20649,2,998),
    (15521,2,998),
    (10178,3,998),
    (4085,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableLinden6b7n400k16 : Table policyLinden6b7n400k16 16 16 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLinden6b7n400k16_16⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 384 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n369k18 : Mid.Policy := ⟨369, 384, 18, 7, 17026, 90949, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n369k18_18 : Covers policyMaple6b6n369k18 18 18 := by
  refine ⟨[(25583,1,1),
    (11260,2,998),
    (2399,2,998),
    (0,2,998)],?_⟩
  decide +kernel

theorem tableMaple6b6n369k18 : Table policyMaple6b6n369k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n369k18_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 399 with witness sizes from 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n369k14 : Mid.Policy := ⟨369, 399, 14, 7, 14845, 90368, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n369k14_14 : Covers policyMaple6b6n369k14 14 14 := by
  refine ⟨[(15324,1,2),
    (10568,2,21),
    (4841,2,32),
    (487,2,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMaple6b6n369k14 : Table policyMaple6b6n369k14 14 14 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n369k14_14⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

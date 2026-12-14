module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 399 with witness sizes from 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n369k13 : Mid.Policy := ⟨369, 399, 13, 7, 14369, 90232, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n369k13_13 : Covers policyMaple6b6n369k13 13 13 := by
  refine ⟨[(12750,1,2),
    (9172,2,21),
    (3640,2,32),
    (0,2,32)],?_⟩
  decide +kernel

theorem tableMaple6b6n369k13 : Table policyMaple6b6n369k13 13 13 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n369k13_13⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

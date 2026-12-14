module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 399 with witness sizes from 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n369k15 : Mid.Policy := ⟨369, 399, 15, 7, 15824, 90512, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n369k15_15 : Covers policyMaple6b6n369k15 15 15 := by
  refine ⟨[(17890,1,2),
    (12306,2,21),
    (8438,2,21),
    (3611,2,32),
    (637,2,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMaple6b6n369k15 : Table policyMaple6b6n369k15 15 15 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n369k15_15⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

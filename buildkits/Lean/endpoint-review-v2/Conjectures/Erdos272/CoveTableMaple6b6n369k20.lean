module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 369 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n369k20 : Mid.Policy := ⟨369, 369, 20, 7, 17981, 91250, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n369k20_20 : Covers policyMaple6b6n369k20 20 20 := by
  refine ⟨[(30702,1,1),
    (15796,2,998),
    (8094,2,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableMaple6b6n369k20 : Table policyMaple6b6n369k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n369k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

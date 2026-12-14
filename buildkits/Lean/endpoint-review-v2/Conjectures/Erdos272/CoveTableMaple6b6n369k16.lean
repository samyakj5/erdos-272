module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 399 with witness sizes from 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n369k16 : Mid.Policy := ⟨369, 399, 16, 7, 16213, 90664, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n369k16_16 : Covers policyMaple6b6n369k16 16 16 := by
  refine ⟨[(20448,1,2),
    (16865,2,14),
    (11872,2,21),
    (7004,2,32),
    (3648,2,32),
    (1864,2,32),
    (839,2,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMaple6b6n369k16 : Table policyMaple6b6n369k16 16 16 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n369k16_16⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

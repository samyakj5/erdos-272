module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 376 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n369k19 : Mid.Policy := ⟨369, 376, 19, 7, 17716, 91096, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n369k19_19 : Covers policyMaple6b6n369k19 19 19 := by
  refine ⟨[(28146,1,1),
    (13340,2,998),
    (5054,2,998),
    (1043,2,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMaple6b6n369k19 : Table policyMaple6b6n369k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n369k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

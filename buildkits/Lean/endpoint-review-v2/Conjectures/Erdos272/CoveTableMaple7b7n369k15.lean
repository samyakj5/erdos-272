module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 399 with witness sizes from 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n369k15 : Mid.Policy := ⟨369, 399, 15, 8, 15824, 92618, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n369k15_15 : Covers policyMaple7b7n369k15 15 15 := by
  refine ⟨[(45594,1,1),
    (32842,2,998),
    (26779,2,998),
    (24177,2,998),
    (20575,2,998),
    (18665,2,998),
    (16247,3,998),
    (14105,3,998),
    (12298,3,998),
    (9098,3,998),
    (3920,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableMaple7b7n369k15 : Table policyMaple7b7n369k15 15 15 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n369k15_15⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

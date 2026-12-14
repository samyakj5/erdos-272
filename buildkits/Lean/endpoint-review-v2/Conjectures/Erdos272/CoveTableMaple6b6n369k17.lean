module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 399 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n369k17 : Mid.Policy := ⟨369, 399, 17, 7, 16949, 90810, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n369k17_17 : Covers policyMaple6b6n369k17 17 17 := by
  refine ⟨[(23012,1,2),
    (18409,2,14),
    (13594,2,21),
    (10769,2,21),
    (7270,2,32),
    (5097,2,32),
    (4032,2,32),
    (3445,2,32),
    (3202,2,32),
    (3075,2,32),
    (3019,2,32),
    (2950,2,32),
    (2929,2,32),
    (2922,2,32),
    (2920,2,32),
    (1211,2,50),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMaple6b6n369k17 : Table policyMaple6b6n369k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n369k17_17⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

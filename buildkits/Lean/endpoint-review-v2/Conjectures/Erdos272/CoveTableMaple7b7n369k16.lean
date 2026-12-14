module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 399 with witness sizes from 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n369k16 : Mid.Policy := ⟨369, 399, 16, 8, 16213, 92770, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n369k16_16 : Covers policyMaple7b7n369k16 16 16 := by
  refine ⟨[(48152,1,1),
    (34129,2,998),
    (28362,2,998),
    (26045,2,998),
    (22608,2,998),
    (20881,2,998),
    (18159,3,998),
    (16171,3,998),
    (14577,3,998),
    (13471,3,998),
    (10786,3,998),
    (6461,3,998),
    (1985,3,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple7b7n369k16 : Table policyMaple7b7n369k16 16 16 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n369k16_16⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

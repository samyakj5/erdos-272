module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 384 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n369k18 : Mid.Policy := ⟨369, 384, 18, 8, 17026, 93064, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n369k18_18 : Covers policyMaple7b7n369k18 18 18 := by
  refine ⟨[(53278,1,1),
    (36601,2,998),
    (30976,2,998),
    (26678,2,998),
    (22286,3,998),
    (19563,3,998),
    (17952,3,998),
    (16861,3,998),
    (16243,3,998),
    (14208,3,998),
    (12689,3,998),
    (9678,3,998),
    (7141,3,998),
    (3694,4,998),
    (1859,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple7b7n369k18 : Table policyMaple7b7n369k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n369k18_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

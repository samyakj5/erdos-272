module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 399 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n369k17 : Mid.Policy := ⟨369, 399, 17, 8, 16949, 92925, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n369k17_17 : Covers policyMaple7b7n369k17 17 17 := by
  refine ⟨[(50707,1,1),
    (35722,2,998),
    (29927,2,998),
    (27941,2,998),
    (24696,2,998),
    (23249,2,998),
    (20276,3,998),
    (18276,3,998),
    (16909,3,998),
    (15982,3,998),
    (15258,3,998),
    (14789,3,998),
    (12785,3,998),
    (11098,3,998),
    (7798,3,998),
    (4628,3,998),
    (1446,3,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMaple7b7n369k17 : Table policyMaple7b7n369k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n369k17_17⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

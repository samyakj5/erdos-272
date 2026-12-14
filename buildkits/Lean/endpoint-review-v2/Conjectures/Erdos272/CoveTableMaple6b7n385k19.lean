module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 385 through 399 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b7n385k19 : Mid.Policy := ⟨385, 399, 19, 8, 17138, 90479, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b7n385k19_19 : Covers policyMaple6b7n385k19 19 19 := by
  refine ⟨[(52379,1,1),
    (35443,2,998),
    (29929,2,998),
    (25826,2,998),
    (20867,3,998),
    (18024,3,998),
    (16494,3,998),
    (13982,3,998),
    (10491,3,998),
    (7894,3,998),
    (4307,4,998),
    (322,4,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMaple6b7n385k19 : Table policyMaple6b7n385k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b7n385k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 385 through 399 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b7n385k18 : Mid.Policy := ⟨385, 399, 18, 8, 16349, 90344, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b7n385k18_18 : Covers policyMaple6b7n385k18 18 18 := by
  refine ⟨[(49917,1,1),
    (33164,2,998),
    (27508,2,998),
    (23153,2,998),
    (18212,3,998),
    (15297,3,998),
    (11884,3,998),
    (7505,3,998),
    (3898,3,998),
    (758,3,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMaple6b7n385k18 : Table policyMaple6b7n385k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b7n385k18_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

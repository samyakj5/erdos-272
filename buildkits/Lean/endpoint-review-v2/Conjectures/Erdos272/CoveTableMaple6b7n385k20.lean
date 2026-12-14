module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 385 through 399 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b7n385k20 : Mid.Policy := ⟨385, 399, 20, 8, 17506, 90621, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b7n385k20_20 : Covers policyMaple6b7n385k20 20 20 := by
  refine ⟨[(54835,1,1),
    (36997,2,998),
    (31797,2,998),
    (27826,2,998),
    (23067,3,998),
    (20485,3,998),
    (19169,3,998),
    (18597,3,998),
    (18239,3,998),
    (16441,3,998),
    (15361,3,998),
    (12959,3,998),
    (10264,4,998),
    (7742,4,998),
    (5300,4,998),
    (2813,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple6b7n385k20 : Table policyMaple6b7n385k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b7n385k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

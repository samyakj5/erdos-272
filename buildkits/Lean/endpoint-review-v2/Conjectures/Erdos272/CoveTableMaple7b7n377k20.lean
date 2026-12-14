module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 377 through 384 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n377k20 : Mid.Policy := ⟨377, 384, 20, 8, 17712, 92858, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n377k20_20 : Covers policyMaple7b7n377k20 20 20 := by
  refine ⟨[(55684,1,1),
    (37005,2,998),
    (29358,2,998),
    (23413,3,998),
    (20328,3,998),
    (18841,3,998),
    (16391,3,998),
    (13202,3,998),
    (10995,3,998),
    (7990,4,998),
    (5161,4,998),
    (2335,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple7b7n377k20 : Table policyMaple7b7n377k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n377k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

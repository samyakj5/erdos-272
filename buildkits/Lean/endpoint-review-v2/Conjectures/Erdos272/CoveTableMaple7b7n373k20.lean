module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 373 through 376 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n373k20 : Mid.Policy := ⟨373, 376, 20, 8, 17832, 92865, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n373k20_20 : Covers policyMaple7b7n373k20 20 20 := by
  refine ⟨[(57270,1,1),
    (38390,2,998),
    (33031,2,998),
    (29126,2,998),
    (24086,3,998),
    (21586,3,998),
    (20400,3,998),
    (19850,3,998),
    (19505,3,998),
    (17664,3,998),
    (16625,3,998),
    (14236,3,998),
    (11572,4,998),
    (9189,4,998),
    (6986,4,998),
    (4842,4,998),
    (2653,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple7b7n373k20 : Table policyMaple7b7n373k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n373k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

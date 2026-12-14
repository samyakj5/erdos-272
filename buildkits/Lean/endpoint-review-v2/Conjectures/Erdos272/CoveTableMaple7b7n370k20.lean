module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 370 through 370 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n370k20 : Mid.Policy := ⟨370, 370, 20, 8, 17922, 93565, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n370k20_20 : Covers policyMaple7b7n370k20 20 20 := by
  refine ⟨[(57788,1,1),
    (38727,2,998),
    (31108,2,998),
    (25009,3,998),
    (21892,3,998),
    (20451,3,998),
    (19783,3,998),
    (17715,3,998),
    (16534,3,998),
    (14049,3,998),
    (11329,4,998),
    (8905,4,998),
    (6606,4,998),
    (4382,4,998),
    (2120,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple7b7n370k20 : Table policyMaple7b7n370k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n370k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

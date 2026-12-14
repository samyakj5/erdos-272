module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 371 through 372 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n371k20 : Mid.Policy := ⟨371, 372, 20, 8, 17874, 93272, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n371k20_20 : Covers policyMaple7b7n371k20 20 20 := by
  refine ⟨[(57673,1,1),
    (38671,2,998),
    (31061,2,998),
    (25054,3,998),
    (22138,3,998),
    (20624,3,998),
    (19939,3,998),
    (19517,3,998),
    (17652,3,998),
    (16586,3,998),
    (14202,3,998),
    (11532,4,998),
    (9151,4,998),
    (6929,4,998),
    (4764,4,998),
    (2594,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple7b7n371k20 : Table policyMaple7b7n371k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n371k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

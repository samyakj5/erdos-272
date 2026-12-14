module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n575k18 : Mid.Policy := ⟨575, 631, 18, 10, 11325, 88789, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n575k18_18 : Covers policyMangrove6b9n575k18 18 18 := by
  refine ⟨[(53821,1,2),
    (44897,2,6),
    (42172,2,6),
    (35623,2,9),
    (33047,2,9),
    (28513,2,21),
    (26137,2,32),
    (24200,3,21),
    (20772,3,32),
    (16956,3,32),
    (14039,3,21),
    (11559,3,21),
    (9493,3,21),
    (5508,3,32),
    (2166,3,32),
    (829,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b9n575k18 : Table policyMangrove6b9n575k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n575k18_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

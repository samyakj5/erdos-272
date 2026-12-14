module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove7b11n575k31 : Mid.Policy := ⟨575, 631, 31, 12, 15237, 91285, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove7b11n575k31_31 : Covers policyMangrove7b11n575k31 31 31 := by
  refine ⟨[(136543,1,1),
    (90734,2,1),
    (60211,3,998),
    (46833,4,998),
    (41035,4,998),
    (37357,5,998),
    (35313,5,998),
    (33852,5,998),
    (33131,4,0),
    (31620,4,0),
    (29921,4,0),
    (28046,4,0),
    (25881,4,0),
    (23429,4,0),
    (20563,4,0),
    (17168,4,0),
    (12870,3,0),
    (6081,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove7b11n575k31 : Table policyMangrove7b11n575k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove7b11n575k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

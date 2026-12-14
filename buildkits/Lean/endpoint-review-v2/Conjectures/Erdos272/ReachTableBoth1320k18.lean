module

public import Conjectures.Erdos272.ReachCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1499 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k18 : Mid.Policy := ⟨1320, 1499, 0, 0, 13662, 92841, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k18 : WorstPoint.checkGains 18 46223 1320 180 = true := by decide +kernel

theorem cBoth1320k18_18 : Covers policyBoth1320k18 18 18 := by
  refine ⟨[(153372,1,1),
    (101532,2,1),
    (83715,2,1),
    (62882,3,1),
    (53275,3,1),
    (48078,3,1),
    (44751,3,1),
    (40309,4,1),
    (36998,4,1),
    (34079,4,1),
    (31675,4,1),
    (29522,4,1),
    (28043,4,1),
    (26532,4,1),
    (25460,4,1),
    (24505,4,1),
    (22916,4,1),
    (21262,4,1),
    (19515,4,1),
    (17174,4,1),
    (14259,4,1),
    (10165,4,1),
    (4502,4,1),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableBoth1320k18 : Table policyBoth1320k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k18_18⟩

end Conjectures.Erdos272.ShortBound.Reach

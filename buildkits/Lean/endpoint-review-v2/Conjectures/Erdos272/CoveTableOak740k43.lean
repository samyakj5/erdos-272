module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 43 to 46. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak740k43 : Mid.Policy := ⟨740, 799, 8, 5, 13938, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak740k43_43 : Covers policyOak740k43 43 46 := by
  refine ⟨[(160157,3,2),
    (130551,4,2),
    (113244,5,2),
    (98102,5,2),
    (89744,5,2),
    (85094,5,2),
    (82371,5,2),
    (65585,4,4),
    (54523,4,4),
    (47321,4,4),
    (42453,4,4),
    (39060,4,4),
    (30933,4,6),
    (24595,4,6),
    (19490,4,6),
    (15042,4,6),
    (11835,3,6),
    (8247,3,6),
    (3898,3,6),
    (230,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableOak740k43 : Table policyOak740k43 43 46 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak740k43_43⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

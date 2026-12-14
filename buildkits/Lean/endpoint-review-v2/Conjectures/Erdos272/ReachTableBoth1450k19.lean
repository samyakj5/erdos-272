module

public import Conjectures.Erdos272.ReachCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1450 through 1499 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1450k19 : Mid.Policy := ⟨1450, 1499, 0, 0, 12438, 93558, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1450k19 : WorstPoint.checkGains 19 50518 1450 50 = true := by decide +kernel

theorem cBoth1450k19_19 : Covers policyBoth1450k19 19 19 := by
  refine ⟨[(156098,1,1),
    (92146,2,1),
    (54541,3,1),
    (39697,3,1),
    (25136,4,1),
    (14441,4,1),
    (3717,4,1),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableBoth1450k19 : Table policyBoth1450k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1450k19_19⟩

end Conjectures.Erdos272.ShortBound.Reach

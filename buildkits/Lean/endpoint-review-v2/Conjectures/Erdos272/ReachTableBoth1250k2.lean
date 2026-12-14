module

public import Conjectures.Erdos272.ReachCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1250 through 1499 with witness sizes from 2 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1250k2 : Mid.Policy := ⟨1250, 1499, 0, 0, 14428, 81400, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cBoth1250k2_2 : Covers policyBoth1250k2 2 10 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cBoth1250k2_11 : Covers policyBoth1250k2 11 11 := by
  refine ⟨[(16200,1,2),
    (9000,2,32),
    (1585,2,21),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableBoth1250k2 : Table policyBoth1250k2 2 11 := by
  intro h hh hm
  by_cases h2 : h ≤ 10
  · exact ⟨_,_,by omega,h2,cBoth1250k2_2⟩
  exact ⟨_,_,by omega,by omega,cBoth1250k2_11⟩

end Conjectures.Erdos272.ShortBound.Reach

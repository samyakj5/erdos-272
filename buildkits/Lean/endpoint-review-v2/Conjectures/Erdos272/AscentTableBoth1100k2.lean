module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 2 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k2 : Mid.Policy := ⟨1100, 1199, 7, 5, 7705, 82200, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cBoth1100k2_2 : Covers policyBoth1100k2 2 9 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cBoth1100k2_10 : Covers policyBoth1100k2 10 10 := by
  refine ⟨[(4164,1,2),
    (0,2,21)],?_⟩
  decide +kernel

theorem cBoth1100k2_11 : Covers policyBoth1100k2 11 11 := by
  refine ⟨[(22346,1,2),
    (19066,2,32),
    (12887,2,32),
    (7155,2,21),
    (1136,2,21),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableBoth1100k2 : Table policyBoth1100k2 2 11 := by
  intro h hh hm
  by_cases h2 : h ≤ 9
  · exact ⟨_,_,by omega,h2,cBoth1100k2_2⟩
  by_cases h10 : h ≤ 10
  · exact ⟨_,_,by omega,h10,cBoth1100k2_10⟩
  exact ⟨_,_,by omega,by omega,cBoth1100k2_11⟩

end Conjectures.Erdos272.ShortBound.Ascent

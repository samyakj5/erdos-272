module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1319 with witness sizes from 2 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k2 : Mid.Policy := ⟨1200, 1319, 7, 5, 14567, 82200, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cBoth1200k2_2 : Covers policyBoth1200k2 2 10 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cBoth1200k2_11 : Covers policyBoth1200k2 11 11 := by
  refine ⟨[(13634,1,2),
    (9878,2,14),
    (6559,2,14),
    (3612,2,14),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableBoth1200k2 : Table policyBoth1200k2 2 11 := by
  intro h hh hm
  by_cases h2 : h ≤ 10
  · exact ⟨_,_,by omega,h2,cBoth1200k2_2⟩
  exact ⟨_,_,by omega,by omega,cBoth1200k2_11⟩

end Conjectures.Erdos272.ShortBound.Slope

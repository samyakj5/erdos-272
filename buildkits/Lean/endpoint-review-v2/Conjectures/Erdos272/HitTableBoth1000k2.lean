module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 2 to 10. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k2 : Mid.Policy := ⟨1000, 1099, 8, 5, 4332, 82200, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cBoth1000k2_2 : Covers policyBoth1000k2 2 9 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cBoth1000k2_10 : Covers policyBoth1000k2 10 10 := by
  refine ⟨[(14800,1,2),
    (13231,2,32),
    (10799,2,21),
    (7861,2,21),
    (1032,2,32),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableBoth1000k2 : Table policyBoth1000k2 2 10 := by
  intro h hh hm
  by_cases h2 : h ≤ 9
  · exact ⟨_,_,by omega,h2,cBoth1000k2_2⟩
  exact ⟨_,_,by omega,by omega,cBoth1000k2_10⟩

end Conjectures.Erdos272.ShortBound.HitCheck

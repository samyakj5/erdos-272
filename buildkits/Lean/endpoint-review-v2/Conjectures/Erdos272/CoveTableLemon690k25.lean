module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 25 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLemon690k25 : Mid.Policy := ⟨690, 739, 2, 1, 11573, 88000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLemon690k25_25 : Covers policyLemon690k25 25 26 := by
  refine ⟨[(125045,1,1),
    (85035,2,1),
    (64473,2,998),
    (45073,3,998),
    (32510,4,998),
    (26108,4,998),
    (19936,5,998),
    (15252,5,998),
    (9290,4,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableLemon690k25 : Table policyLemon690k25 25 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLemon690k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

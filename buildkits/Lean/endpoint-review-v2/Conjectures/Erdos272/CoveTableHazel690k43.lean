module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 43 to 44. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k43 : Mid.Policy := ⟨690, 739, 8, 5, 14596, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cHazel690k43_43 : Covers policyHazel690k43 43 44 := by
  refine ⟨[(155372,3,2),
    (125148,4,2),
    (111055,4,2),
    (97135,4,2),
    (88769,4,2),
    (83638,4,2),
    (79740,5,2),
    (77726,5,2),
    (60587,4,4),
    (49602,4,4),
    (42494,4,4),
    (37677,4,4),
    (34310,4,4),
    (25943,4,6),
    (19479,4,6),
    (15172,3,6),
    (10780,3,6),
    (5919,3,6),
    (364,2,6),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableHazel690k43 : Table policyHazel690k43 43 44 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel690k43_43⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

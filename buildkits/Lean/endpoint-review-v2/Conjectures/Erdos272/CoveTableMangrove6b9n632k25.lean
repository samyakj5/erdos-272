module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 646 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n632k25 : Mid.Policy := ⟨632, 646, 25, 10, 12297, 89345, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n632k25_25 : Covers policyMangrove6b9n632k25 25 25 := by
  refine ⟨[(51478,1,2),
    (38664,2,4),
    (36696,2,4),
    (28666,2,6),
    (23465,3,6),
    (15855,3,9),
    (8057,3,14),
    (161,3,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b9n632k25 : Table policyMangrove6b9n632k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n632k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

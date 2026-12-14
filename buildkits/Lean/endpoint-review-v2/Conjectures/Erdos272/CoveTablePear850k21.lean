module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 21 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear850k21 : Mid.Policy := ⟨850, 899, 8, 5, 8879, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear850k21_21 : Covers policyPear850k21 21 22 := by
  refine ⟨[(111795,1,1),
    (71600,2,1),
    (53899,2,998),
    (34738,3,998),
    (22241,4,998),
    (13424,4,998),
    (6485,4,998),
    (3110,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem cPear850k21_23 : Covers policyPear850k21 23 23 := by
  refine ⟨[(142383,1,1),
    (93529,2,1),
    (72258,2,998),
    (49075,3,998),
    (34541,4,998),
    (27523,4,998),
    (20951,5,998),
    (15860,5,998),
    (11703,4,0),
    (2169,4,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tablePear850k21 : Table policyPear850k21 21 23 := by
  intro h hh hm
  by_cases h21 : h ≤ 22
  · exact ⟨_,_,by omega,h21,cPear850k21_21⟩
  exact ⟨_,_,by omega,by omega,cPear850k21_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

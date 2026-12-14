module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear740k21 : Mid.Policy := ⟨740, 799, 17, 10, 9797, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear740k21_21 : Covers policyPear740k21 21 21 := by
  refine ⟨[(108393,1,1),
    (64073,2,998),
    (41373,3,998),
    (32476,3,998),
    (23795,4,998),
    (17720,4,998),
    (12861,4,998),
    (8220,4,998),
    (1112,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tablePear740k21 : Table policyPear740k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cPear740k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

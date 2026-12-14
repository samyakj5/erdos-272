module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n500k21 : Mid.Policy := ⟨500, 574, 21, 10, 14706, 91417, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n500k21_21 : Covers policyFir7b9n500k21 21 21 := by
  refine ⟨[(78583,1,1),
    (49536,2,998),
    (41088,2,998),
    (32227,3,998),
    (26860,3,998),
    (23187,3,998),
    (19975,3,998),
    (15636,4,998),
    (12443,4,998),
    (9024,4,998),
    (3844,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b9n500k21 : Table policyFir7b9n500k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n500k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

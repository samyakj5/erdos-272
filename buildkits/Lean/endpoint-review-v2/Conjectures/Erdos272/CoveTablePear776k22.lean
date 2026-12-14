module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 776 through 799 with witness sizes from 22 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear776k22 : Mid.Policy := ⟨776, 799, 9, 5, 9774, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear776k22_22 : Covers policyPear776k22 22 23 := by
  refine ⟨[(102068,1,1),
    (56560,2,998),
    (33487,3,998),
    (24394,3,998),
    (14276,4,998),
    (6102,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem cPear776k22_24 : Covers policyPear776k22 24 24 := by
  refine ⟨[(132996,1,1),
    (87677,2,1),
    (67143,2,998),
    (45603,3,998),
    (32182,4,998),
    (25443,4,998),
    (18983,5,998),
    (13820,5,998),
    (5782,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tablePear776k22 : Table policyPear776k22 22 24 := by
  intro h hh hm
  by_cases h22 : h ≤ 23
  · exact ⟨_,_,by omega,h22,cPear776k22_22⟩
  exact ⟨_,_,by omega,by omega,cPear776k22_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

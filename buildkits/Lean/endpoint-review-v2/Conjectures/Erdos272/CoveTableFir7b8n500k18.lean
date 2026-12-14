module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b8n500k18 : Mid.Policy := ⟨500, 574, 18, 9, 13195, 91111, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b8n500k18_18 : Covers policyFir7b8n500k18 18 18 := by
  refine ⟨[(42889,1,2),
    (37779,2,6),
    (30412,2,9),
    (27144,2,9),
    (22679,2,14),
    (17878,2,32),
    (15577,2,21),
    (11534,3,21),
    (8069,3,21),
    (2921,3,32),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableFir7b8n500k18 : Table policyFir7b8n500k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b8n500k18_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

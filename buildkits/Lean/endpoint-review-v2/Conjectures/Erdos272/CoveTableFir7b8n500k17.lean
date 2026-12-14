module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b8n500k17 : Mid.Policy := ⟨500, 574, 17, 9, 12895, 91016, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b8n500k17_17 : Covers policyFir7b8n500k17 17 17 := by
  refine ⟨[(40984,1,2),
    (38377,2,6),
    (31198,2,9),
    (27969,2,9),
    (23135,2,21),
    (17930,2,32),
    (15326,2,21),
    (12308,3,21),
    (9500,3,21),
    (4423,3,32),
    (105,3,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableFir7b8n500k17 : Table policyFir7b8n500k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b8n500k17_17⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

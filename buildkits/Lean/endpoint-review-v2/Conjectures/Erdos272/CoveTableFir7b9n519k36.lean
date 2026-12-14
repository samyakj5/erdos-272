module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 519 through 537 with witness sizes from 36 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n519k36 : Mid.Policy := ⟨519, 537, 36, 10, 17426, 83595, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n519k36_36 : Covers policyFir7b9n519k36 36 36 := by
  refine ⟨[(99720,1,1),
    (60874,2,998),
    (44830,3,998),
    (34335,4,998),
    (31267,4,998),
    (29102,5,998),
    (28304,5,998),
    (28076,5,998),
    (27934,5,0),
    (27255,4,0),
    (26620,4,0),
    (26067,4,0),
    (24671,4,0),
    (23304,4,0),
    (21022,4,0),
    (18681,4,0),
    (16170,4,0),
    (13469,4,0),
    (10506,4,0),
    (6938,4,0),
    (3271,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b9n519k36 : Table policyFir7b9n519k36 36 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n519k36_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

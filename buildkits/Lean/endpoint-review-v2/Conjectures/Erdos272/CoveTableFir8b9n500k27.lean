module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 574 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir8b9n500k27 : Mid.Policy := ⟨500, 574, 27, 10, 16609, 93643, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir8b9n500k27_27 : Covers policyFir8b9n500k27 27 27 := by
  refine ⟨[(88357,1,1),
    (53960,2,998),
    (38793,3,998),
    (32857,3,998),
    (26013,4,998),
    (21774,4,998),
    (19683,4,998),
    (18727,4,998),
    (17272,4,998),
    (16523,4,998),
    (15086,4,998),
    (13122,4,998),
    (10958,4,0),
    (7881,3,0),
    (1624,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir8b9n500k27 : Table policyFir8b9n500k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir8b9n500k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

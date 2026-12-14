module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 36 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir9b9n500k36 : Mid.Policy := ⟨500, 518, 36, 10, 18060, 84303, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir9b9n500k36_36 : Covers policyFir9b9n500k36 36 36 := by
  refine ⟨[(103697,1,1),
    (63309,2,998),
    (46615,3,998),
    (36171,4,998),
    (31845,5,998),
    (30439,5,998),
    (29347,5,0),
    (28540,5,0),
    (27219,4,0),
    (25995,4,0),
    (23869,4,0),
    (20823,4,0),
    (17667,4,0),
    (14371,4,0),
    (10875,4,0),
    (7973,3,0),
    (4029,3,0),
    (223,2,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir9b9n500k36 : Table policyFir9b9n500k36 36 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir9b9n500k36_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

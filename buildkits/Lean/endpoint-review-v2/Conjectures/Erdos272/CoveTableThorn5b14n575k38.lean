module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 593 with witness sizes from 38 to 38. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b14n575k38 : Mid.Policy := ⟨575, 593, 38, 15, 16144, 83103, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b14n575k38_38 : Covers policyThorn5b14n575k38 38 38 := by
  refine ⟨[(159354,2,1),
    (126038,3,1),
    (109028,4,0),
    (87893,4,0),
    (73230,4,0),
    (63182,4,0),
    (55261,4,0),
    (47646,5,0),
    (42604,4,0),
    (36384,5,0),
    (31603,5,0),
    (27963,5,0),
    (25162,5,0),
    (21915,4,0),
    (17909,4,0),
    (13791,4,0),
    (9464,4,0),
    (5824,3,0),
    (647,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableThorn5b14n575k38 : Table policyThorn5b14n575k38 38 38 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b14n575k38_38⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

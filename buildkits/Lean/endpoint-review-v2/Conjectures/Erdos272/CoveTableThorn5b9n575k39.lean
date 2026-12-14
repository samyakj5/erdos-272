module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 609 with witness sizes from 39 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b9n575k39 : Mid.Policy := ⟨575, 609, 39, 10, 16533, 81490, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b9n575k39_39 : Covers policyThorn5b9n575k39 39 39 := by
  refine ⟨[(89815,1,1),
    (53794,2,998),
    (38710,3,998),
    (29077,4,998),
    (24847,5,998),
    (22147,5,998),
    (19516,4,0),
    (16881,4,0),
    (14144,4,0),
    (11301,4,0),
    (8133,4,0),
    (5490,3,0),
    (1646,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableThorn5b9n575k39 : Table policyThorn5b9n575k39 39 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b9n575k39_39⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

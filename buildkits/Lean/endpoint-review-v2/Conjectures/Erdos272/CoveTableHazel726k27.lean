module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 726 through 739 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel726k27 : Mid.Policy := ⟨726, 739, 8, 5, 11089, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cHazel726k27_27 : Covers policyHazel726k27 27 27 := by
  refine ⟨[(147007,2,1),
    (111999,3,1),
    (86196,4,1),
    (71259,4,998),
    (60784,5,998),
    (53529,5,0),
    (45738,5,0),
    (38608,4,0),
    (29463,4,0),
    (17375,4,0),
    (2223,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableHazel726k27 : Table policyHazel726k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel726k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

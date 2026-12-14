module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 726 through 739 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel726k24 : Mid.Policy := ⟨726, 739, 8, 5, 10384, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cHazel726k24_24 : Covers policyHazel726k24 24 24 := by
  refine ⟨[(170841,1,1),
    (103986,2,1),
    (64248,3,998),
    (43694,4,998),
    (34971,4,998),
    (27639,5,998),
    (20791,4,0),
    (8580,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableHazel726k24 : Table policyHazel726k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel726k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

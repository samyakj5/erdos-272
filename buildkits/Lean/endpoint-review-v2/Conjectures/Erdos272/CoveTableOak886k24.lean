module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 886 through 899 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak886k24 : Mid.Policy := ⟨886, 899, 7, 5, 8524, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak886k24_24 : Covers policyOak886k24 24 24 := by
  refine ⟨[(221629,1,1),
    (127765,2,1),
    (98272,3,1),
    (73661,3,998),
    (53330,4,998),
    (40837,5,998),
    (34588,5,998),
    (27580,5,0),
    (18321,4,0),
    (5712,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak886k24 : Table policyOak886k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak886k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

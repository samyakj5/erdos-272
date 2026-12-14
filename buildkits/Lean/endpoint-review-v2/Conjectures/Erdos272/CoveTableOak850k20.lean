module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 20 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k20 : Mid.Policy := ⟨850, 899, 7, 5, 8471, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak850k20_20 : Covers policyOak850k20 20 21 := by
  refine ⟨[(129130,1,1),
    (87218,2,1),
    (61691,2,998),
    (37741,3,998),
    (21749,4,998),
    (10925,4,998),
    (1240,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableOak850k20 : Table policyOak850k20 20 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak850k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

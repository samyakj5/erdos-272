module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 33 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak850k33 : Mid.Policy := ⟨850, 899, 7, 5, 11351, 94400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak850k33_33 : Covers policyOak850k33 33 39 := by
  refine ⟨[(189239,3,0),
    (151261,5,0),
    (129151,5,0),
    (115625,5,0),
    (96458,5,0),
    (75470,5,0),
    (57882,5,0),
    (45984,4,0),
    (33885,4,0),
    (20290,4,0),
    (7563,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak850k33 : Table policyOak850k33 33 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak850k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 776 through 799 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyOak776k26 : Mid.Policy := ⟨776, 799, 8, 5, 10176, 94500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cOak776k26_26 : Covers policyOak776k26 26 26 := by
  refine ⟨[(228955,1,1),
    (132670,2,1),
    (102911,3,1),
    (80639,3,998),
    (61608,4,998),
    (50409,5,998),
    (45228,5,0),
    (38906,5,0),
    (32417,4,0),
    (23113,4,0),
    (13053,3,0),
    (5279,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableOak776k26 : Table policyOak776k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cOak776k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

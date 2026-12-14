module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 39 to 44. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLemon690k39 : Mid.Policy := ⟨690, 739, 2, 1, 14596, 88000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLemon690k39_39 : Covers policyLemon690k39 39 44 := by
  refine ⟨[(160752,3,0),
    (128148,4,0),
    (110535,4,0),
    (90041,4,0),
    (73350,4,0),
    (60962,4,0),
    (49068,5,0),
    (39272,5,0),
    (32673,4,0),
    (26296,4,0),
    (20634,4,0),
    (13843,4,0),
    (8192,3,0),
    (289,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableLemon690k39 : Table policyLemon690k39 39 44 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLemon690k39_39⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

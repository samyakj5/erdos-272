module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 624 with witness sizes from 40 to 40. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n575k40 : Mid.Policy := ⟨575, 624, 40, 6, 16732, 79880, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n575k40_40 : Covers policyThorn5b5n575k40 40 40 := by
  refine ⟨[(7947,1,2),
    (3914,2,9),
    (932,2,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n575k40 : Table policyThorn5b5n575k40 40 40 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n575k40_40⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

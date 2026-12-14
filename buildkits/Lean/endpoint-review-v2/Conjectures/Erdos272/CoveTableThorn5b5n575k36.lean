module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 36 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n575k36 : Mid.Policy := ⟨575, 631, 36, 6, 16128, 86338, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n575k36_36 : Covers policyThorn5b5n575k36 36 36 := by
  refine ⟨[(1489,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n575k36 : Table policyThorn5b5n575k36 36 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n575k36_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

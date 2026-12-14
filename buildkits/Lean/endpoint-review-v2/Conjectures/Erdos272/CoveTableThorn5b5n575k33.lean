module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 33 to 33. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n575k33 : Mid.Policy := ⟨575, 631, 33, 6, 15690, 88605, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n575k33_33 : Covers policyThorn5b5n575k33 33 33 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n575k33 : Table policyThorn5b5n575k33 33 33 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n575k33_33⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

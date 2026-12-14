module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 32 to 32. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n575k32 : Mid.Policy := ⟨575, 631, 32, 6, 15396, 88497, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n575k32_32 : Covers policyThorn5b5n575k32 32 32 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n575k32 : Table policyThorn5b5n575k32 32 32 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n575k32_32⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

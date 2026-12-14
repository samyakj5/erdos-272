module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 34 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n575k34 : Mid.Policy := ⟨575, 631, 34, 6, 15795, 88716, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n575k34_34 : Covers policyThorn5b5n575k34 34 34 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n575k34 : Table policyThorn5b5n575k34 34 34 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n575k34_34⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

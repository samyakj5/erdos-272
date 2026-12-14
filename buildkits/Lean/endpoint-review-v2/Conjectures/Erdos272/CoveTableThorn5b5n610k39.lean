module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 610 through 631 with witness sizes from 39 to 39. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n610k39 : Mid.Policy := ⟨610, 631, 39, 6, 15531, 85413, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n610k39_39 : Covers policyThorn5b5n610k39 39 39 := by
  refine ⟨[(817,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n610k39 : Table policyThorn5b5n610k39 39 39 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n610k39_39⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

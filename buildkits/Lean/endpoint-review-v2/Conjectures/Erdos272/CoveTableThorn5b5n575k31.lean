module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n575k31 : Mid.Policy := ⟨575, 631, 31, 6, 15237, 88392, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n575k31_31 : Covers policyThorn5b5n575k31 31 31 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n575k31 : Table policyThorn5b5n575k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n575k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 660 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b6n632k23 : Mid.Policy := ⟨632, 660, 23, 7, 11808, 89213, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b6n632k23_23 : Covers policyMangrove6b6n632k23 23 23 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b6n632k23 : Table policyMangrove6b6n632k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b6n632k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

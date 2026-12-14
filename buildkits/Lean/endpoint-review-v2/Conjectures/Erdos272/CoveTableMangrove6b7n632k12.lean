module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 12 to 12. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b7n632k12 : Mid.Policy := ⟨632, 689, 12, 8, 7821, 88664, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b7n632k12_12 : Covers policyMangrove6b7n632k12 12 12 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b7n632k12 : Table policyMangrove6b7n632k12 12 12 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b7n632k12_12⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

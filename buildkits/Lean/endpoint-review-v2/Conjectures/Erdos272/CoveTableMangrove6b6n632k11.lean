module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 11 to 11. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b6n632k11 : Mid.Policy := ⟨632, 689, 11, 7, 7492, 88630, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b6n632k11_11 : Covers policyMangrove6b6n632k11 11 11 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b6n632k11 : Table policyMangrove6b6n632k11 11 11 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b6n632k11_11⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b6n575k31 : Mid.Policy := ⟨575, 631, 31, 7, 15237, 89883, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b6n575k31_31 : Covers policyMangrove6b6n575k31 31 31 := by
  refine ⟨[(7510,1,2),
    (2977,2,6),
    (0,2,9)],?_⟩
  decide +kernel

theorem tableMangrove6b6n575k31 : Table policyMangrove6b6n575k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b6n575k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

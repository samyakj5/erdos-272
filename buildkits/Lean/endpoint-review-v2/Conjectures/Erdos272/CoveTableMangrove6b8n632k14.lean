module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 14 to 14. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n632k14 : Mid.Policy := ⟨632, 689, 14, 9, 8778, 88741, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n632k14_14 : Covers policyMangrove6b8n632k14 14 14 := by
  refine ⟨[(10943,1,2),
    (6834,2,9),
    (0,2,14)],?_⟩
  decide +kernel

theorem tableMangrove6b8n632k14 : Table policyMangrove6b8n632k14 14 14 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n632k14_14⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

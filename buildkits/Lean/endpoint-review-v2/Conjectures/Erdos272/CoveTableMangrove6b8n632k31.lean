module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n632k31 : Mid.Policy := ⟨632, 689, 31, 9, 13845, 89802, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n632k31_31 : Covers policyMangrove6b8n632k31 31 31 := by
  refine ⟨[(36781,1,2),
    (26022,2,4),
    (23956,3,4),
    (18063,2,6),
    (13527,3,6),
    (6716,3,9),
    (2839,2,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b8n632k31 : Table policyMangrove6b8n632k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n632k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

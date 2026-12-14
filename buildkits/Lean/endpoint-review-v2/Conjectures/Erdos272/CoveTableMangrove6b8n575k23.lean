module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b8n575k23 : Mid.Policy := ⟨575, 631, 23, 9, 13226, 89149, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b8n575k23_23 : Covers policyMangrove6b8n575k23 23 23 := by
  refine ⟨[(36069,1,2),
    (32542,2,4),
    (23228,2,6),
    (21364,2,6),
    (15516,2,9),
    (10797,3,9),
    (3503,3,14),
    (0,2,14)],?_⟩
  decide +kernel

theorem tableMangrove6b8n575k23 : Table policyMangrove6b8n575k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b8n575k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

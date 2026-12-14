module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 661 through 689 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n661k23 : Mid.Policy := ⟨661, 689, 23, 10, 11311, 88803, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n661k23_23 : Covers policyMangrove6b9n661k23 23 23 := by
  refine ⟨[(42816,1,2),
    (34374,2,4),
    (32963,2,4),
    (23965,2,6),
    (19939,3,6),
    (11394,3,9),
    (7402,3,9),
    (369,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b9n661k23 : Table policyMangrove6b9n661k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n661k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

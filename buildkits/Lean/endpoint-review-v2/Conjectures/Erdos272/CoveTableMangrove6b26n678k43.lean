module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 678 through 689 with witness sizes from 43 to 43. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b26n678k43 : Mid.Policy := ⟨678, 689, 43, 27, 14510, 87382, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b26n678k43_43 : Covers policyMangrove6b26n678k43 43 43 := by
  refine ⟨[(158653,3,2),
    (131180,4,2),
    (118829,4,2),
    (104803,5,2),
    (97067,5,2),
    (92966,5,2),
    (90704,5,2),
    (75015,4,4),
    (64598,4,4),
    (58109,4,4),
    (54058,4,4),
    (46840,4,6),
    (41832,4,6),
    (37967,4,6),
    (31076,4,9),
    (25739,4,9),
    (18649,4,14),
    (12459,4,14),
    (7752,3,14),
    (2157,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b26n678k43 : Table policyMangrove6b26n678k43 43 43 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b26n678k43_43⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

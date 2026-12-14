module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b10n632k28 : Mid.Policy := ⟨632, 689, 28, 11, 13089, 89562, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b10n632k28_28 : Covers policyMangrove6b10n632k28 28 28 := by
  refine ⟨[(82907,1,2),
    (75551,2,2),
    (55499,2,4),
    (47733,3,4),
    (38877,3,6),
    (35985,3,6),
    (30056,3,9),
    (25326,4,9),
    (19103,4,14),
    (15857,4,14),
    (11650,4,21),
    (7052,3,21),
    (582,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b10n632k28 : Table policyMangrove6b10n632k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b10n632k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

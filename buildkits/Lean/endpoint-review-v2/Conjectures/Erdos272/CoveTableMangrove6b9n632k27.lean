module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n632k27 : Mid.Policy := ⟨632, 689, 27, 10, 12997, 89488, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n632k27_27 : Covers policyMangrove6b9n632k27 27 27 := by
  refine ⟨[(54500,1,2),
    (38996,2,4),
    (35400,3,4),
    (25271,3,6),
    (22340,3,6),
    (15838,3,9),
    (9004,3,14),
    (2366,3,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b9n632k27 : Table policyMangrove6b9n632k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n632k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

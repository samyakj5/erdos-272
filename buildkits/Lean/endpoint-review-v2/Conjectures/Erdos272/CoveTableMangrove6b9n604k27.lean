module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n604k27 : Mid.Policy := ⟨604, 631, 27, 10, 13409, 89818, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n604k27_27 : Covers policyMangrove6b9n604k27 27 27 := by
  refine ⟨[(60845,1,2),
    (43972,2,4),
    (40027,3,4),
    (30589,3,6),
    (27340,3,6),
    (21009,3,9),
    (14645,3,14),
    (6537,4,21),
    (679,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b9n604k27 : Table policyMangrove6b9n604k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n604k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

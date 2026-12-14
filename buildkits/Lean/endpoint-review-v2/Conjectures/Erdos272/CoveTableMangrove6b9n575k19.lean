module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n575k19 : Mid.Policy := ⟨575, 631, 19, 10, 11875, 88855, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n575k19_19 : Covers policyMangrove6b9n575k19 19 19 := by
  refine ⟨[(55494,1,2),
    (52597,2,4),
    (43306,2,6),
    (40742,2,6),
    (34583,2,9),
    (32109,2,9),
    (28011,2,21),
    (23891,3,21),
    (21238,3,14),
    (16247,3,32),
    (12732,3,21),
    (9989,3,21),
    (5696,3,32),
    (2381,3,32),
    (602,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b9n575k19 : Table policyMangrove6b9n575k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n575k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

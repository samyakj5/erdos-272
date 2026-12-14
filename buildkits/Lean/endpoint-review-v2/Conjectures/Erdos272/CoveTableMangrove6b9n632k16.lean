module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b9n632k16 : Mid.Policy := ⟨632, 689, 16, 10, 9598, 88829, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b9n632k16_16 : Covers policyMangrove6b9n632k16 16 16 := by
  refine ⟨[(37754,1,2),
    (35219,2,6),
    (27067,2,9),
    (23149,2,9),
    (17634,2,14),
    (11546,2,21),
    (6085,2,32),
    (28,3,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b9n632k16 : Table policyMangrove6b9n632k16 16 16 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b9n632k16_16⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

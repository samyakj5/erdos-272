module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b11n632k21 : Mid.Policy := ⟨632, 689, 21, 12, 11474, 89091, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b11n632k21_21 : Covers policyMangrove6b11n632k21 21 21 := by
  refine ⟨[(102365,1,1),
    (60706,2,998),
    (50156,2,998),
    (36164,3,998),
    (29374,3,998),
    (21610,4,998),
    (15655,4,998),
    (10161,4,998),
    (5916,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b11n632k21 : Table policyMangrove6b11n632k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b11n632k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

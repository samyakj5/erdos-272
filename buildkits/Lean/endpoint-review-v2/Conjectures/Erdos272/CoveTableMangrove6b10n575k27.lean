module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b10n575k27 : Mid.Policy := ⟨575, 603, 27, 11, 14066, 89492, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b10n575k27_27 : Covers policyMangrove6b10n575k27 27 27 := by
  refine ⟨[(98335,1,1),
    (56948,2,998),
    (37428,3,998),
    (26057,4,998),
    (18904,4,998),
    (14239,5,998),
    (9036,3,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableMangrove6b10n575k27 : Table policyMangrove6b10n575k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b10n575k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

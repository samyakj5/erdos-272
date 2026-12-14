module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b10n575k28 : Mid.Policy := ⟨575, 603, 28, 11, 14158, 89585, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b10n575k28_28 : Covers policyMangrove6b10n575k28 28 28 := by
  refine ⟨[(99981,1,1),
    (57388,2,998),
    (38214,3,998),
    (27028,4,998),
    (20195,4,998),
    (15723,5,998),
    (11053,3,0),
    (2706,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMangrove6b10n575k28 : Table policyMangrove6b10n575k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b10n575k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b10n575k22 : Mid.Policy := ⟨575, 631, 22, 11, 12824, 89071, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b10n575k22_22 : Covers policyMangrove6b10n575k22 22 22 := by
  refine ⟨[(90060,1,1),
    (53270,2,998),
    (44385,2,998),
    (31884,3,998),
    (25729,3,998),
    (18708,4,998),
    (12755,4,998),
    (7938,4,998),
    (127,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMangrove6b10n575k22 : Table policyMangrove6b10n575k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b10n575k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

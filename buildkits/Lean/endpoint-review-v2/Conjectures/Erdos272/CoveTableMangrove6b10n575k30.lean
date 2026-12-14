module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b10n575k30 : Mid.Policy := ⟨575, 603, 30, 11, 14618, 89780, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b10n575k30_30 : Covers policyMangrove6b10n575k30 30 30 := by
  refine ⟨[(103264,1,1),
    (59573,2,998),
    (40213,3,998),
    (29262,4,998),
    (22891,4,998),
    (19735,4,0),
    (15111,4,0),
    (9453,3,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableMangrove6b10n575k30 : Table policyMangrove6b10n575k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b10n575k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b10n632k17 : Mid.Policy := ⟨632, 689, 17, 11, 10038, 88876, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b10n632k17_17 : Covers policyMangrove6b10n632k17 17 17 := by
  refine ⟨[(66188,1,1),
    (36646,2,998),
    (26493,2,998),
    (14594,3,998),
    (4567,3,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b10n632k17 : Table policyMangrove6b10n632k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b10n632k17_17⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

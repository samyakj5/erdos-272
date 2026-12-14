module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b7n604k28 : Mid.Policy := ⟨604, 631, 28, 8, 13499, 89900, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b7n604k28_28 : Covers policyMangrove6b7n604k28 28 28 := by
  refine ⟨[(16061,1,2),
    (14413,2,4),
    (6862,2,6),
    (489,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMangrove6b7n604k28 : Table policyMangrove6b7n604k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b7n604k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 371 through 372 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n371k20 : Mid.Policy := ⟨371, 372, 20, 7, 17874, 91158, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n371k20_20 : Covers policyMaple6b6n371k20 20 20 := by
  refine ⟨[(30137,1,1),
    (15173,2,998),
    (7366,2,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem tableMaple6b6n371k20 : Table policyMaple6b6n371k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n371k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

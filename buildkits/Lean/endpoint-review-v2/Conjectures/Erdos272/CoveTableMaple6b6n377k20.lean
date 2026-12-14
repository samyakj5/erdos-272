module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 377 through 384 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n377k20 : Mid.Policy := ⟨377, 384, 20, 7, 17712, 90782, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n377k20_20 : Covers policyMaple6b6n377k20 20 20 := by
  refine ⟨[(28582,1,1),
    (13639,2,998),
    (5672,2,998),
    (2088,2,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple6b6n377k20 : Table policyMaple6b6n377k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n377k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

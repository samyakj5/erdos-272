module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 377 through 384 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple6b6n377k19 : Mid.Policy := ⟨377, 384, 19, 7, 17331, 90621, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple6b6n377k19_19 : Covers policyMaple6b6n377k19 19 19 := by
  refine ⟨[(26090,1,1),
    (10986,2,998),
    (2374,2,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple6b6n377k19 : Table policyMaple6b6n377k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple6b6n377k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 400 through 449 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLinden6b7n400k19 : Mid.Policy := ⟨400, 449, 19, 8, 17028, 90195, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLinden6b7n400k19_19 : Covers policyLinden6b7n400k19 19 19 := by
  refine ⟨[(47305,1,1),
    (31748,2,998),
    (26212,2,998),
    (21879,2,998),
    (17106,3,998),
    (14068,3,998),
    (10477,3,998),
    (5878,3,998),
    (1971,3,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableLinden6b7n400k19 : Table policyLinden6b7n400k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cLinden6b7n400k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 377 through 384 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n377k19 : Mid.Policy := ⟨377, 384, 19, 8, 17331, 92697, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n377k19_19 : Covers policyMaple7b7n377k19 19 19 := by
  refine ⟨[(53192,1,1),
    (34785,2,998),
    (26929,2,998),
    (20890,3,998),
    (17577,3,998),
    (14149,3,998),
    (10060,3,998),
    (7070,3,998),
    (2748,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple7b7n377k19 : Table policyMaple7b7n377k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n377k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

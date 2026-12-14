module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 376 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n369k19 : Mid.Policy := ⟨369, 376, 19, 8, 17716, 93211, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n369k19_19 : Covers policyMaple7b7n369k19 19 19 := by
  refine ⟨[(55841,1,1),
    (37726,2,998),
    (32159,2,998),
    (28020,2,998),
    (23264,3,998),
    (20633,3,998),
    (19229,3,998),
    (18492,3,998),
    (18085,3,998),
    (16142,3,998),
    (14966,3,998),
    (12322,3,998),
    (10379,3,998),
    (7777,4,998),
    (5027,4,998),
    (2061,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMaple7b7n369k19 : Table policyMaple7b7n369k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n369k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

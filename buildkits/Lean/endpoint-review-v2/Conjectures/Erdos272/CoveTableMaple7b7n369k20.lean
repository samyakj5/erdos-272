module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 369 through 369 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMaple7b7n369k20 : Mid.Policy := ⟨369, 369, 20, 8, 17981, 93426, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMaple7b7n369k20_20 : Covers policyMaple7b7n369k20 20 20 := by
  refine ⟨[(58336,1,1),
    (39373,2,998),
    (33713,2,998),
    (26568,3,998),
    (23237,3,998),
    (21523,3,998),
    (20734,3,998),
    (20399,3,998),
    (20215,3,998),
    (20015,3,998),
    (19937,3,998),
    (19906,3,998),
    (18223,3,998),
    (17268,3,998),
    (14944,3,998),
    (13349,3,998),
    (11191,4,998),
    (9218,4,998),
    (7362,4,998),
    (5559,4,998),
    (3804,4,998),
    (1481,2,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMaple7b7n369k20 : Table policyMaple7b7n369k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMaple7b7n369k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

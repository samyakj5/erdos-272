module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 454 through 456 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b7n454k19 : Mid.Policy := ⟨454, 456, 19, 8, 14403, 90327, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b7n454k19_19 : Covers policyCypress6b7n454k19 19 19 := by
  refine ⟨[(30820,1,2),
    (28395,2,6),
    (21756,2,9),
    (19391,2,9),
    (14634,2,14),
    (9898,2,21),
    (5860,2,32),
    (230,3,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableCypress6b7n454k19 : Table policyCypress6b7n454k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b7n454k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

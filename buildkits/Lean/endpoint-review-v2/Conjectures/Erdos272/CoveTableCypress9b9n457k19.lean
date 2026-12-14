module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 457 through 462 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress9b9n457k19 : Mid.Policy := ⟨457, 462, 19, 10, 14346, 94517, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress9b9n457k19_19 : Covers policyCypress9b9n457k19 19 19 := by
  refine ⟨[(87103,1,1),
    (55237,2,998),
    (45810,2,998),
    (36511,3,998),
    (30978,3,998),
    (28484,3,998),
    (26023,3,998),
    (23699,4,998),
    (21067,4,998),
    (18167,4,998),
    (16006,4,998),
    (14433,4,998),
    (12251,4,998),
    (9349,4,998),
    (6453,3,0),
    (2413,2,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress9b9n457k19 : Table policyCypress9b9n457k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress9b9n457k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

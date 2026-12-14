module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 454 through 456 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress9b9n454k20 : Mid.Policy := ⟨454, 456, 20, 10, 14707, 95400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress9b9n454k20_20 : Covers policyCypress9b9n454k20 20 20 := by
  refine ⟨[(89623,1,1),
    (56188,2,998),
    (46720,2,998),
    (36470,3,998),
    (31128,3,998),
    (27570,3,998),
    (24589,3,998),
    (21457,4,998),
    (18220,4,998),
    (16056,4,998),
    (13620,4,998),
    (10781,4,998),
    (7787,3,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableCypress9b9n454k20 : Table policyCypress9b9n454k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress9b9n454k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

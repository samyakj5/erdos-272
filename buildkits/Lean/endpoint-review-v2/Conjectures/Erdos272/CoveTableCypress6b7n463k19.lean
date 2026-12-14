module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 463 through 474 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b7n463k19 : Mid.Policy := ⟨463, 474, 19, 8, 14246, 89603, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b7n463k19_19 : Covers policyCypress6b7n463k19 19 19 := by
  refine ⟨[(29188,1,2),
    (27011,2,6),
    (20267,2,9),
    (17926,2,9),
    (13130,2,14),
    (8215,2,21),
    (4019,2,32),
    (984,3,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableCypress6b7n463k19 : Table policyCypress6b7n463k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b7n463k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

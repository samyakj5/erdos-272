module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 463 through 474 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b7n463k20 : Mid.Policy := ⟨463, 474, 20, 8, 14558, 89702, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b7n463k20_20 : Covers policyCypress6b7n463k20 20 20 := by
  refine ⟨[(31249,1,2),
    (27459,2,6),
    (20782,2,9),
    (18577,2,9),
    (14047,2,14),
    (9631,2,21),
    (4867,3,21),
    (0,3,32)],?_⟩
  decide +kernel

theorem tableCypress6b7n463k20 : Table policyCypress6b7n463k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b7n463k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

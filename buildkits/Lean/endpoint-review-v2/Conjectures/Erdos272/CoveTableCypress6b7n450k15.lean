module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 15 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b7n450k15 : Mid.Policy := ⟨450, 499, 15, 8, 13168, 89266, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b7n450k15_15 : Covers policyCypress6b7n450k15 15 15 := by
  refine ⟨[(24068,1,2),
    (18811,2,14),
    (15622,2,14),
    (10166,2,21),
    (4412,2,32),
    (312,2,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableCypress6b7n450k15 : Table policyCypress6b7n450k15 15 15 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b7n450k15_15⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

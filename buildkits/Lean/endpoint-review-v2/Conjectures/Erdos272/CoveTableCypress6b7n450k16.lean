module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 16 to 16. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b7n450k16 : Mid.Policy := ⟨450, 499, 16, 8, 13490, 89354, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b7n450k16_16 : Covers policyCypress6b7n450k16 16 16 := by
  refine ⟨[(26202,1,2),
    (22855,2,9),
    (17236,2,14),
    (14338,2,14),
    (9317,2,21),
    (4178,2,32),
    (968,2,32),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableCypress6b7n450k16 : Table policyCypress6b7n450k16 16 16 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b7n450k16_16⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

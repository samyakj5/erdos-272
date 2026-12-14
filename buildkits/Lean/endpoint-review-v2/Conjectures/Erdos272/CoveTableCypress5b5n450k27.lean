module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress5b5n450k27 : Mid.Policy := ⟨450, 499, 27, 6, 18152, 88764, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress5b5n450k27_27 : Covers policyCypress5b5n450k27 27 27 := by
  refine ⟨[(6792,1,2),
    (4244,2,9),
    (243,2,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableCypress5b5n450k27 : Table policyCypress5b5n450k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress5b5n450k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

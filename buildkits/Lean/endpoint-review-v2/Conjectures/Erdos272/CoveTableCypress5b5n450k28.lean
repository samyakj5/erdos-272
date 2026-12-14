module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress5b5n450k28 : Mid.Policy := ⟨450, 499, 28, 6, 18276, 86689, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress5b5n450k28_28 : Covers policyCypress5b5n450k28 28 28 := by
  refine ⟨[(8867,1,2),
    (6212,2,9),
    (2280,2,14),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableCypress5b5n450k28 : Table policyCypress5b5n450k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress5b5n450k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

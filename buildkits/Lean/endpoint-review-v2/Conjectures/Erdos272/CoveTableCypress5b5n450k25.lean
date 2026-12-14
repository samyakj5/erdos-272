module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress5b5n450k25 : Mid.Policy := ⟨450, 499, 25, 6, 17604, 88484, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress5b5n450k25_25 : Covers policyCypress5b5n450k25 25 25 := by
  refine ⟨[(2628,1,2),
    (545,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableCypress5b5n450k25 : Table policyCypress5b5n450k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress5b5n450k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

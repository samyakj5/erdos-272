module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 13 to 13. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b6n450k13 : Mid.Policy := ⟨450, 499, 13, 7, 11956, 89103, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b6n450k13_13 : Covers policyCypress6b6n450k13 13 13 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableCypress6b6n450k13 : Table policyCypress6b6n450k13 13 13 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b6n450k13_13⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

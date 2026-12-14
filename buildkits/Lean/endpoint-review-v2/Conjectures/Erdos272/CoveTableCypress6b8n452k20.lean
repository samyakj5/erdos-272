module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 452 through 453 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n452k20 : Mid.Policy := ⟨452, 453, 20, 9, 14787, 90197, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n452k20_20 : Covers policyCypress6b8n452k20 20 20 := by
  refine ⟨[(62459,1,1),
    (37178,2,998),
    (30061,2,998),
    (20642,3,998),
    (14647,3,998),
    (10144,3,998),
    (2492,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableCypress6b8n452k20 : Table policyCypress6b8n452k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n452k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

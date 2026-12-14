module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 454 through 456 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n454k20 : Mid.Policy := ⟨454, 456, 20, 9, 14707, 90428, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n454k20_20 : Covers policyCypress6b8n454k20 20 20 := by
  refine ⟨[(61555,1,1),
    (36370,2,998),
    (29253,2,998),
    (19705,3,998),
    (13558,3,998),
    (7395,3,998),
    (0,4,998)],?_⟩
  decide +kernel

theorem tableCypress6b8n454k20 : Table policyCypress6b8n454k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n454k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

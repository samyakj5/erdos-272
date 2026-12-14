module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 453 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n450k19 : Mid.Policy := ⟨450, 453, 19, 9, 14570, 89650, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n450k19_19 : Covers policyCypress6b8n450k19 19 19 := by
  refine ⟨[(61462,1,1),
    (37216,2,998),
    (29879,2,998),
    (20910,3,998),
    (14886,3,998),
    (10112,3,998),
    (5269,3,998),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableCypress6b8n450k19 : Table policyCypress6b8n450k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n450k19_19⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

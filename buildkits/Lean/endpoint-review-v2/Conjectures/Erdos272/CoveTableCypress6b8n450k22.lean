module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n450k22 : Mid.Policy := ⟨450, 499, 22, 9, 16306, 89988, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n450k22_22 : Covers policyCypress6b8n450k22 22 22 := by
  refine ⟨[(67790,1,1),
    (43650,2,998),
    (36855,2,998),
    (29828,3,998),
    (25539,3,998),
    (22013,3,998),
    (19041,4,998),
    (17164,4,998),
    (15981,4,998),
    (14095,4,998),
    (11580,4,998),
    (8447,4,998),
    (5597,4,998),
    (2878,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableCypress6b8n450k22 : Table policyCypress6b8n450k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n450k22_22⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

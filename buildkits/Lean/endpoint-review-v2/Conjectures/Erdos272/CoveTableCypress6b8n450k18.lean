module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n450k18 : Mid.Policy := ⟨450, 499, 18, 9, 14421, 89546, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n450k18_18 : Covers policyCypress6b8n450k18 18 18 := by
  refine ⟨[(59343,1,1),
    (39188,2,998),
    (31970,2,998),
    (25467,3,998),
    (21910,3,998),
    (18360,3,998),
    (14519,3,998),
    (12046,3,998),
    (8900,3,998),
    (4649,3,998),
    (674,3,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress6b8n450k18 : Table policyCypress6b8n450k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n450k18_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

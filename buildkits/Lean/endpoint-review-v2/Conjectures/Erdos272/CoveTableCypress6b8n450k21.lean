module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n450k21 : Mid.Policy := ⟨450, 499, 21, 9, 16074, 89871, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n450k21_21 : Covers policyCypress6b8n450k21 21 21 := by
  refine ⟨[(65685,1,1),
    (42448,2,998),
    (35426,2,998),
    (28445,3,998),
    (24021,3,998),
    (20313,3,998),
    (18322,3,998),
    (15901,4,998),
    (14271,4,998),
    (11978,4,998),
    (9005,4,998),
    (5058,4,998),
    (1751,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress6b8n450k21 : Table policyCypress6b8n450k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n450k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

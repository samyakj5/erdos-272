module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 450 through 499 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n450k17 : Mid.Policy := ⟨450, 499, 17, 9, 14098, 89448, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n450k17_17 : Covers policyCypress6b8n450k17 17 17 := by
  refine ⟨[(57219,1,1),
    (38300,2,998),
    (30805,2,998),
    (27439,2,998),
    (22565,3,998),
    (18316,3,998),
    (13918,3,998),
    (10682,3,998),
    (6829,3,998),
    (1573,3,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress6b8n450k17 : Table policyCypress6b8n450k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n450k17_17⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

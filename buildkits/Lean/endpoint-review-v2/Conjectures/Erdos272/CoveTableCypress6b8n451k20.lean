module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 451 through 451 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress6b8n451k20 : Mid.Policy := ⟨451, 451, 20, 9, 14822, 89659, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress6b8n451k20_20 : Covers policyCypress6b8n451k20 20 20 := by
  refine ⟨[(63335,1,1),
    (38162,2,998),
    (31093,2,998),
    (21913,3,998),
    (16104,3,998),
    (11733,3,998),
    (4649,4,998),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableCypress6b8n451k20 : Table policyCypress6b8n451k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress6b8n451k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

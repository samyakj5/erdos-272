module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 24 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear850k24 : Mid.Policy := ⟨850, 899, 9, 5, 9385, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear850k24_24 : Covers policyPear850k24 24 25 := by
  refine ⟨[(115324,1,1),
    (69885,2,1),
    (53612,2,998),
    (33997,3,998),
    (20228,4,998),
    (11731,4,998),
    (2029,4,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem cPear850k24_26 : Covers policyPear850k24 26 26 := by
  refine ⟨[(145913,1,1),
    (91691,2,1),
    (72224,2,998),
    (48545,3,998),
    (33250,4,998),
    (23266,5,998),
    (16750,5,998),
    (7093,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tablePear850k24 : Table policyPear850k24 24 26 := by
  intro h hh hm
  by_cases h24 : h ≤ 25
  · exact ⟨_,_,by omega,h24,cPear850k24_24⟩
  exact ⟨_,_,by omega,by omega,cPear850k24_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

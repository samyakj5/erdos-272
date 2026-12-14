module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 999 with witness sizes from 19 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k19 : Mid.Policy := ⟨900, 999, 8, 5, 8159, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo900k19_19 : Covers policySolo900k19 19 20 := by
  refine ⟨[(73168,1,1),
    (36608,2,998),
    (26433,2,998),
    (10744,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem cSolo900k19_21 : Covers policySolo900k19 21 21 := by
  refine ⟨[(99834,1,1),
    (54423,2,998),
    (30147,3,998),
    (19905,3,998),
    (7215,4,998),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableSolo900k19 : Table policySolo900k19 19 21 := by
  intro h hh hm
  by_cases h19 : h ≤ 20
  · exact ⟨_,_,by omega,h19,cSolo900k19_19⟩
  exact ⟨_,_,by omega,by omega,cSolo900k19_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

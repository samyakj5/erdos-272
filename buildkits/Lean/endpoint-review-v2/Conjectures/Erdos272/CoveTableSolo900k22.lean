module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 999 with witness sizes from 22 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k22 : Mid.Policy := ⟨900, 999, 8, 5, 8546, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo900k22_22 : Covers policySolo900k22 22 22 := by
  refine ⟨[(100945,1,1),
    (53948,2,998),
    (29182,3,998),
    (13933,4,998),
    (2022,4,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem cSolo900k22_23 : Covers policySolo900k22 23 23 := by
  refine ⟨[(129834,1,1),
    (88249,2,1),
    (64862,2,998),
    (42299,3,998),
    (27799,4,998),
    (20232,4,998),
    (11554,5,998),
    (2817,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSolo900k22 : Table policySolo900k22 22 23 := by
  intro h hh hm
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,cSolo900k22_22⟩
  exact ⟨_,_,by omega,by omega,cSolo900k22_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

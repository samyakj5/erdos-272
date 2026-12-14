module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 2 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policySolo1000k2 : Mid.Policy := ⟨1000, 1099, 8, 5, 6558, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo1000k2_2 : Covers policySolo1000k2 2 16 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSolo1000k2_17 : Covers policySolo1000k2 17 17 := by
  refine ⟨[(14500,1,2),
    (10260,2,6),
    (0,2,9)],?_⟩
  decide +kernel

theorem cSolo1000k2_18 : Covers policySolo1000k2 18 18 := by
  refine ⟨[(34500,1,2),
    (23654,2,6),
    (20639,2,6),
    (12341,2,9),
    (6623,3,9),
    (1722,2,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSolo1000k2 : Table policySolo1000k2 2 18 := by
  intro h hh hm
  by_cases h2 : h ≤ 16
  · exact ⟨_,_,by omega,h2,cSolo1000k2_2⟩
  by_cases h17 : h ≤ 17
  · exact ⟨_,_,by omega,h17,cSolo1000k2_17⟩
  exact ⟨_,_,by omega,by omega,cSolo1000k2_18⟩

end Conjectures.Erdos272.ShortBound.HitCheck

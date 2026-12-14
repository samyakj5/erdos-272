module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 999 with witness sizes from 2 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k2 : Mid.Policy := ⟨900, 999, 8, 5, 7303, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo900k2_2 : Covers policySolo900k2 2 14 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSolo900k2_15 : Covers policySolo900k2 15 16 := by
  refine ⟨[(5390,1,2),
    (0,2,9)],?_⟩
  decide +kernel

theorem cSolo900k2_17 : Covers policySolo900k2 17 17 := by
  refine ⟨[(25389,1,2),
    (19761,2,6),
    (10129,2,9),
    (6456,2,9),
    (0,2,14)],?_⟩
  decide +kernel

theorem cSolo900k2_18 : Covers policySolo900k2 18 18 := by
  refine ⟨[(47612,1,2),
    (45714,2,4),
    (35080,2,6),
    (31628,2,6),
    (23971,2,9),
    (21228,2,9),
    (15936,2,14),
    (8499,3,14),
    (3511,3,14),
    (0,2,21)],?_⟩
  decide +kernel

theorem tableSolo900k2 : Table policySolo900k2 2 18 := by
  intro h hh hm
  by_cases h2 : h ≤ 14
  · exact ⟨_,_,by omega,h2,cSolo900k2_2⟩
  by_cases h15 : h ≤ 16
  · exact ⟨_,_,by omega,h15,cSolo900k2_15⟩
  by_cases h17 : h ≤ 17
  · exact ⟨_,_,by omega,h17,cSolo900k2_17⟩
  exact ⟨_,_,by omega,by omega,cSolo900k2_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

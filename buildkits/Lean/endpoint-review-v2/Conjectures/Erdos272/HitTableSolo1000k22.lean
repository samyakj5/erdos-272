module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 22 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policySolo1000k22 : Mid.Policy := ⟨1000, 1099, 8, 5, 7678, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo1000k22_22 : Covers policySolo1000k22 22 22 := by
  refine ⟨[(82500,1,2),
    (58810,2,4),
    (51042,3,4),
    (38777,3,6),
    (34463,3,6),
    (26354,3,9),
    (22594,3,9),
    (13749,4,14),
    (4268,4,21),
    (0,3,9)],?_⟩
  decide +kernel

theorem cSolo1000k22_23 : Covers policySolo1000k22 23 23 := by
  refine ⟨[(108500,1,2),
    (98203,2,2),
    (96893,2,2),
    (75905,2,4),
    (62058,3,4),
    (57949,3,4),
    (47811,3,6),
    (43023,4,6),
    (38679,3,9),
    (32855,4,9),
    (24639,4,21),
    (20155,4,14),
    (17308,4,14),
    (14078,4,21),
    (10155,4,21),
    (4680,4,21),
    (1792,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSolo1000k22 : Table policySolo1000k22 22 23 := by
  intro h hh hm
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,cSolo1000k22_22⟩
  exact ⟨_,_,by omega,by omega,cSolo1000k22_23⟩

end Conjectures.Erdos272.ShortBound.HitCheck

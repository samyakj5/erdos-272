module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 19 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policySolo1000k19 : Mid.Policy := ⟨1000, 1099, 8, 5, 7329, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo1000k19_19 : Covers policySolo1000k19 19 20 := by
  refine ⟨[(57500,1,2),
    (49015,2,4),
    (47428,2,4),
    (37565,2,6),
    (34921,2,6),
    (27865,2,9),
    (21542,3,9),
    (18033,3,9),
    (10317,3,14),
    (1538,3,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1000k19_21 : Covers policySolo1000k19 21 21 := by
  refine ⟨[(81500,1,2),
    (60328,2,4),
    (56070,2,4),
    (53095,3,4),
    (41409,3,6),
    (37485,3,6),
    (29353,3,9),
    (25378,3,9),
    (18971,3,14),
    (12875,4,14),
    (4653,4,21),
    (1267,2,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSolo1000k19 : Table policySolo1000k19 19 21 := by
  intro h hh hm
  by_cases h19 : h ≤ 20
  · exact ⟨_,_,by omega,h19,cSolo1000k19_19⟩
  exact ⟨_,_,by omega,by omega,cSolo1000k19_21⟩

end Conjectures.Erdos272.ShortBound.HitCheck

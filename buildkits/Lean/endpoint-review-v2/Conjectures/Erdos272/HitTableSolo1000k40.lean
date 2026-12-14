module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 40 to 53. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policySolo1000k40 : Mid.Policy := ⟨1000, 1099, 8, 5, 11091, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo1000k40_40 : Covers policySolo1000k40 40 46 := by
  refine ⟨[(171918,4,2),
    (149602,6,2),
    (138106,6,2),
    (132867,6,2),
    (130471,6,2),
    (119723,5,4),
    (106682,5,4),
    (95224,5,4),
    (84680,5,4),
    (75644,5,4),
    (68844,5,4),
    (63906,5,4),
    (60417,5,4),
    (53206,5,6),
    (47597,5,6),
    (43138,5,6),
    (34404,5,9),
    (26737,5,9),
    (19883,5,9),
    (14464,4,9),
    (8242,4,9),
    (1519,3,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1000k40_47 : Covers policySolo1000k40 47 53 := by
  refine ⟨[(163795,3,2),
    (124200,5,2),
    (103901,5,2),
    (90801,5,2),
    (83388,5,2),
    (79416,5,2),
    (77034,6,2),
    (58998,5,4),
    (48283,5,4),
    (41833,5,4),
    (37766,5,4),
    (29397,5,6),
    (24613,4,6),
    (20775,4,6),
    (13542,4,9),
    (6696,4,9),
    (3881,3,6),
    (217,2,6),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSolo1000k40 : Table policySolo1000k40 40 53 := by
  intro h hh hm
  by_cases h40 : h ≤ 46
  · exact ⟨_,_,by omega,h40,cSolo1000k40_40⟩
  exact ⟨_,_,by omega,by omega,cSolo1000k40_47⟩

end Conjectures.Erdos272.ShortBound.HitCheck

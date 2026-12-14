module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 24 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policySolo1000k24 : Mid.Policy := ⟨1000, 1099, 8, 5, 8054, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo1000k24_24 : Covers policySolo1000k24 24 24 := by
  refine ⟨[(109500,1,2),
    (95804,2,2),
    (94151,2,2),
    (71564,2,4),
    (58283,3,4),
    (55057,3,4),
    (45516,3,6),
    (40041,4,6),
    (35250,3,9),
    (29429,4,9),
    (21720,4,21),
    (17199,4,14),
    (11725,4,21),
    (6416,4,21),
    (2445,3,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1000k24_25 : Covers policySolo1000k24 25 25 := by
  refine ⟨[(137500,1,2),
    (114879,2,2),
    (105067,3,2),
    (103145,3,2),
    (77874,3,4),
    (67304,3,4),
    (61968,4,4),
    (53130,4,6),
    (48166,4,6),
    (39748,4,14),
    (34248,4,21),
    (29815,4,21),
    (26521,5,21),
    (23751,5,32),
    (20951,5,32),
    (17767,5,32),
    (15729,5,32),
    (12893,4,21),
    (6595,4,21),
    (955,3,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSolo1000k24 : Table policySolo1000k24 24 25 := by
  intro h hh hm
  by_cases h24 : h ≤ 24
  · exact ⟨_,_,by omega,h24,cSolo1000k24_24⟩
  exact ⟨_,_,by omega,by omega,cSolo1000k24_25⟩

end Conjectures.Erdos272.ShortBound.HitCheck

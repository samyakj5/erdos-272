module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1630 through 1759 with witness sizes from 22 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1630k22 : Mid.Policy := ⟨1630, 1759, 0, 0, 16570, 93707, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1630k22 : WorstPoint.checkGains 22 59428 1630 130 = true := by decide +kernel

theorem c1630k22_22 : Covers policy1630k22 22 22 := by
  refine ⟨[(153000,2,2),
    (134499,3,2),
    (133011,3,2),
    (101853,3,4),
    (83548,4,4),
    (74328,4,4),
    (69290,4,4),
    (60403,4,6),
    (54247,4,6),
    (49562,4,6),
    (41374,4,14),
    (33453,5,14),
    (29736,5,9),
    (22364,5,21),
    (17673,5,14),
    (14327,5,14),
    (7464,5,21),
    (0,3,14)],?_⟩
  decide +kernel

theorem c1630k22_23 : Covers policy1630k22 23 23 := by
  refine ⟨[(162801,2,2),
    (140379,3,2),
    (134469,4,2),
    (107271,3,4),
    (87381,4,4),
    (78026,4,4),
    (73301,4,4),
    (69860,5,4),
    (61259,5,6),
    (55661,5,6),
    (48395,5,9),
    (39778,5,14),
    (32376,5,21),
    (27399,5,21),
    (23988,5,21),
    (19559,5,32),
    (15139,5,32),
    (12387,4,21),
    (4311,4,21),
    (0,2,6)],?_⟩
  decide +kernel

theorem table1630k22 : Table policy1630k22 22 23 := by
  intro h hh hm
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,c1630k22_22⟩
  exact ⟨_,_,by omega,by omega,c1630k22_23⟩

end Conjectures.Erdos272.ShortBound.Probe

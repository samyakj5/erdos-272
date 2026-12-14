module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1759 with witness sizes from 30 to 34. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1500k30 : Mid.Policy := ⟨1500, 1759, 0, 0, 18323, 95699, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1500k30 : WorstPoint.checkGains 30 73446 1500 260 = true := by decide +kernel

theorem c1500k30_30 : Covers policy1500k30 30 32 := by
  refine ⟨[(182444,5,2),
    (172248,6,2),
    (143271,6,4),
    (137524,7,4),
    (124394,7,9),
    (116675,7,9),
    (108233,7,14),
    (102483,7,21),
    (98898,6,32),
    (94989,6,32),
    (90542,6,32),
    (87158,6,21),
    (83584,6,21),
    (79657,6,21),
    (75236,6,21),
    (69916,6,21),
    (65392,6,14),
    (60290,6,14),
    (55330,5,14),
    (48529,5,14),
    (38540,5,14),
    (31152,5,6),
    (20604,5,6),
    (16693,4,4),
    (9932,4,4),
    (2246,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem c1500k30_33 : Covers policy1500k30 33 34 := by
  refine ⟨[(176864,6,2),
    (169253,7,2),
    (143263,7,4),
    (135731,6,4),
    (130150,6,4),
    (126181,6,4),
    (120334,6,6),
    (112899,6,4),
    (104427,6,4),
    (96206,6,4),
    (86927,6,4),
    (76257,6,4),
    (64712,6,4),
    (54536,5,4),
    (43765,5,4),
    (32170,5,4),
    (20913,4,4),
    (4935,4,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem table1500k30 : Table policy1500k30 30 34 := by
  intro h hh hm
  by_cases h30 : h ≤ 32
  · exact ⟨_,_,by omega,h30,c1500k30_30⟩
  exact ⟨_,_,by omega,by omega,c1500k30_33⟩

end Conjectures.Erdos272.ShortBound.Probe

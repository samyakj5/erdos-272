module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1759 with witness sizes from 2 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1500k2 : Mid.Policy := ⟨1500, 1759, 0, 0, 18323, 84000, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem c1500k2_2 : Covers policy1500k2 2 11 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem c1500k2_12 : Covers policy1500k2 12 12 := by
  refine ⟨[(14729,1,2),
    (10196,2,9),
    (7609,2,9),
    (0,2,14)],?_⟩
  decide +kernel

theorem c1500k2_13 : Covers policy1500k2 13 13 := by
  refine ⟨[(31752,1,2),
    (21615,2,9),
    (17006,2,9),
    (10393,2,14),
    (5998,2,14),
    (3144,2,14),
    (0,2,21)],?_⟩
  decide +kernel

theorem c1500k2_14 : Covers policy1500k2 14 14 := by
  refine ⟨[(50136,1,2),
    (42688,2,6),
    (40322,2,6),
    (33887,2,9),
    (27335,2,9),
    (24583,2,9),
    (20683,2,14),
    (13783,2,32),
    (4363,3,21),
    (0,3,21)],?_⟩
  decide +kernel

theorem c1500k2_15 : Covers policy1500k2 15 15 := by
  refine ⟨[(69881,1,2),
    (67261,2,4),
    (57978,2,6),
    (50069,2,6),
    (47703,2,6),
    (42322,2,9),
    (38806,2,14),
    (35419,2,9),
    (31931,3,9),
    (25445,3,21),
    (20395,3,21),
    (12274,3,32),
    (4983,3,21),
    (0,3,21)],?_⟩
  decide +kernel

theorem table1500k2 : Table policy1500k2 2 15 := by
  intro h hh hm
  by_cases h2 : h ≤ 11
  · exact ⟨_,_,by omega,h2,c1500k2_2⟩
  by_cases h12 : h ≤ 12
  · exact ⟨_,_,by omega,h12,c1500k2_12⟩
  by_cases h13 : h ≤ 13
  · exact ⟨_,_,by omega,h13,c1500k2_13⟩
  by_cases h14 : h ≤ 14
  · exact ⟨_,_,by omega,h14,c1500k2_14⟩
  exact ⟨_,_,by omega,by omega,c1500k2_15⟩

end Conjectures.Erdos272.ShortBound.Probe

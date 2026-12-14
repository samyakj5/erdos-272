module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 2 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1100k2 : Mid.Policy := ⟨1100, 1199, 7, 5, 9334, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSoloCell1100k2_2 : Covers policySoloCell1100k2 2 14 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSoloCell1100k2_15 : Covers policySoloCell1100k2 15 15 := by
  refine ⟨[(3774,1,2),
    (0,2,9)],?_⟩
  decide +kernel

theorem cSoloCell1100k2_16 : Covers policySoloCell1100k2 16 18 := by
  refine ⟨[(42864,1,2),
    (36110,2,6),
    (34255,2,6),
    (25469,2,9),
    (22023,2,9),
    (16937,2,14),
    (10858,2,21),
    (1779,3,21),
    (0,2,21)],?_⟩
  decide +kernel

theorem cSoloCell1100k2_19 : Covers policySoloCell1100k2 19 19 := by
  refine ⟨[(64683,1,2),
    (52406,2,4),
    (50036,2,4),
    (39959,2,6),
    (35153,3,6),
    (25244,3,9),
    (20125,3,9),
    (11827,3,14),
    (6753,3,14),
    (0,3,21)],?_⟩
  decide +kernel

theorem cSoloCell1100k2_20 : Covers policySoloCell1100k2 20 20 := by
  refine ⟨[(88319,1,2),
    (67302,2,4),
    (62006,2,4),
    (59141,3,4),
    (46611,3,6),
    (42383,3,6),
    (35634,3,9),
    (30976,3,9),
    (24258,3,21),
    (20625,3,14),
    (16270,4,14),
    (11154,4,21),
    (4716,4,21),
    (0,3,21)],?_⟩
  decide +kernel

theorem tableSoloCell1100k2 : Table policySoloCell1100k2 2 20 := by
  intro h hh hm
  by_cases h2 : h ≤ 14
  · exact ⟨_,_,by omega,h2,cSoloCell1100k2_2⟩
  by_cases h15 : h ≤ 15
  · exact ⟨_,_,by omega,h15,cSoloCell1100k2_15⟩
  by_cases h16 : h ≤ 18
  · exact ⟨_,_,by omega,h16,cSoloCell1100k2_16⟩
  by_cases h19 : h ≤ 19
  · exact ⟨_,_,by omega,h19,cSoloCell1100k2_19⟩
  exact ⟨_,_,by omega,by omega,cSoloCell1100k2_20⟩

end Conjectures.Erdos272.ShortBound.Ascent

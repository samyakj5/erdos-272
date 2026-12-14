module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 40 to 58. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policySoloCell1100k40 : Mid.Policy := ⟨1100, 1199, 7, 5, 12166, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSoloCell1100k40_40 : Covers policySoloCell1100k40 40 46 := by
  refine ⟨[(174117,4,2),
    (151142,6,2),
    (138857,6,2),
    (133073,6,2),
    (130319,6,2),
    (118790,5,4),
    (116529,6,2),
    (102448,5,4),
    (91318,5,4),
    (80018,5,4),
    (71206,5,4),
    (64532,5,4),
    (59643,5,4),
    (56104,5,4),
    (48465,5,6),
    (42258,5,6),
    (36841,5,6),
    (31835,5,6),
    (27241,5,6),
    (20283,4,9),
    (12859,4,9),
    (9049,4,6),
    (5030,3,6),
    (0,2,6)],?_⟩
  decide +kernel

theorem cSoloCell1100k40_47 : Covers policySoloCell1100k40 47 54 := by
  refine ⟨[(146252,4,2),
    (116783,5,2),
    (97469,5,2),
    (86536,5,2),
    (80223,5,2),
    (76213,6,2),
    (57177,5,4),
    (45585,5,4),
    (38347,5,4),
    (33614,5,4),
    (30445,5,4),
    (23532,4,6),
    (17796,4,6),
    (12624,4,6),
    (7641,4,6),
    (2753,3,6),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSoloCell1100k40_55 : Covers policySoloCell1100k40 55 58 := by
  refine ⟨[(139153,3,2),
    (99943,4,2),
    (75772,4,2),
    (60495,5,2),
    (53837,5,2),
    (50901,5,2),
    (35694,4,4),
    (26358,4,4),
    (20189,4,4),
    (15701,4,4),
    (12439,4,4),
    (5927,3,6),
    (4210,2,4),
    (2798,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSoloCell1100k40 : Table policySoloCell1100k40 40 58 := by
  intro h hh hm
  by_cases h40 : h ≤ 46
  · exact ⟨_,_,by omega,h40,cSoloCell1100k40_40⟩
  by_cases h47 : h ≤ 54
  · exact ⟨_,_,by omega,h47,cSoloCell1100k40_47⟩
  exact ⟨_,_,by omega,by omega,cSoloCell1100k40_55⟩

end Conjectures.Erdos272.ShortBound.Ascent

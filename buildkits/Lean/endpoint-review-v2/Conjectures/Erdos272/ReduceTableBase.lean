module

public import Conjectures.Erdos272.ReduceRange

/-! Kernel certificate for the joint covering estimate on 4000 to 4999 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mid

def policyBase : Policy := ⟨4000, 4999, 86250, 86250, 9000, 85000, false⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

theorem cBase_2 : Covers policyBase 2 17 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cBase_18 : Covers policyBase 18 20 := by
  refine ⟨[(23897,1,2),
    (9021,2,12),
    (0,2,12)],?_⟩
  decide +kernel

theorem cBase_21 : Covers policyBase 21 23 := by
  refine ⟨[(58929,1,2),
    (36795,2,10),
    (26631,3,9),
    (18545,3,10),
    (11063,3,12),
    (2969,3,14),
    (0,3,10)],?_⟩
  decide +kernel

theorem cBase_24 : Covers policyBase 24 25 := by
  refine ⟨[(84999,1,2),
    (53051,2,7),
    (35837,3,10),
    (28192,3,8),
    (21279,4,9),
    (13309,4,14),
    (4705,4,14),
    (251,4,10),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBase_26 : Covers policyBase 26 27 := by
  refine ⟨[(89079,2,4),
    (53843,3,7),
    (40178,4,9),
    (30278,4,14),
    (26321,4,9),
    (22379,4,14),
    (17325,5,14),
    (11599,5,14),
    (5131,5,14),
    (0,4,12)],?_⟩
  decide +kernel

theorem cBase_28 : Covers policyBase 28 29 := by
  refine ⟨[(100402,2,4),
    (65257,3,6),
    (49006,4,8),
    (38940,4,14),
    (32132,5,14),
    (26748,5,16),
    (23594,5,16),
    (20344,5,18),
    (17379,5,16),
    (15101,5,14),
    (12272,6,14),
    (8950,6,14),
    (3392,5,14),
    (0,2,10)],?_⟩
  decide +kernel

theorem cBase_30 : Covers policyBase 30 31 := by
  refine ⟨[(103945,3,3),
    (68900,4,5),
    (54191,5,7),
    (44552,5,12),
    (38529,5,14),
    (34593,5,16),
    (30388,6,21),
    (27140,6,21),
    (24162,6,24),
    (21197,6,27),
    (18506,6,27),
    (16059,6,27),
    (13805,6,27),
    (11247,6,14),
    (5585,5,14),
    (0,4,7)],?_⟩
  decide +kernel

theorem cBase_32 : Covers policyBase 32 32 := by
  refine ⟨[(104544,3,3),
    (69269,4,5),
    (53957,5,7),
    (44372,5,12),
    (37107,6,14),
    (32642,6,16),
    (28399,6,21),
    (24908,6,24),
    (22176,6,24),
    (19687,7,24),
    (16953,6,21),
    (12475,6,14),
    (3965,5,14),
    (0,3,5)],?_⟩
  decide +kernel

theorem cBase_33 : Covers policyBase 33 33 := by
  refine ⟨[(108666,3,3),
    (73125,4,5),
    (57391,5,7),
    (46733,6,12),
    (40223,6,14),
    (35276,6,21),
    (31289,6,27),
    (28247,6,31),
    (25116,7,35),
    (22066,6,39),
    (19095,6,21),
    (14836,6,14),
    (6124,6,14),
    (0,3,6)],?_⟩
  decide +kernel

theorem cBase_34 : Covers policyBase 34 34 := by
  refine ⟨[(113174,3,3),
    (73440,5,5),
    (60316,5,7),
    (48633,6,14),
    (43626,6,14),
    (39168,6,21),
    (35019,7,27),
    (32376,7,27),
    (29287,7,44),
    (26549,6,44),
    (23822,6,24),
    (20066,6,21),
    (14828,6,14),
    (4790,5,14),
    (0,3,5)],?_⟩
  decide +kernel

theorem cBase_35 : Covers policyBase 35 35 := by
  refine ⟨[(105761,4,3),
    (72999,5,5),
    (55877,6,12),
    (49991,6,12),
    (44251,7,18),
    (40601,7,21),
    (37320,7,31),
    (34780,7,39),
    (31671,7,44),
    (28207,7,31),
    (24419,7,21),
    (21139,6,14),
    (15112,6,14),
    (2373,5,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBase_36 : Covers policyBase 36 37 := by
  refine ⟨[(115193,4,3),
    (84346,6,4),
    (71439,6,6),
    (60992,7,12),
    (55163,7,18),
    (51075,7,27),
    (48800,7,31),
    (46913,7,44),
    (45776,7,44),
    (44404,7,44),
    (42751,7,44),
    (40801,7,44),
    (38465,7,44),
    (35827,7,39),
    (32956,7,31),
    (29099,7,31),
    (25798,7,18),
    (22689,6,14),
    (16381,6,12),
    (3741,5,12),
    (0,2,4)],?_⟩
  decide +kernel

theorem cBase_38 : Covers policyBase 38 40 := by
  refine ⟨[(119042,5,3),
    (93086,6,5),
    (81908,7,6),
    (73391,7,12),
    (67397,8,18),
    (64009,8,24),
    (60640,8,27),
    (57128,8,31),
    (54150,7,31),
    (51197,7,31),
    (48110,7,31),
    (44768,7,31),
    (40973,7,31),
    (37249,7,24),
    (33081,7,18),
    (28254,7,14),
    (20942,6,12),
    (7542,6,10),
    (0,4,4)],?_⟩
  decide +kernel

theorem cBase_41 : Covers policyBase 41 49 := by
  refine ⟨[(149140,7,3),
    (135796,9,5),
    (127979,8,12),
    (123210,8,16),
    (111881,9,10),
    (102606,9,10),
    (95555,8,12),
    (88544,8,16),
    (82639,8,18),
    (77172,8,16),
    (71306,8,16),
    (65071,8,16),
    (58756,8,14),
    (51884,8,14),
    (44241,7,12),
    (34370,7,12),
    (24961,6,7),
    (9498,6,7),
    (49,3,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem cBase_50 : Covers policyBase 50 199 := by
  refine ⟨[(133775,8,2),
    (99633,9,3),
    (66127,8,4),
    (37708,7,4),
    (8444,6,5),
    (0,2,3)],?_⟩
  decide +kernel

theorem tableBase : Table policyBase := by
  intro h hh hm
  change 25*h ≤ 4999 at hm
  by_cases h2 : h ≤ 17
  · exact ⟨_,_,by omega,h2,cBase_2⟩
  by_cases h18 : h ≤ 20
  · exact ⟨_,_,by omega,h18,cBase_18⟩
  by_cases h21 : h ≤ 23
  · exact ⟨_,_,by omega,h21,cBase_21⟩
  by_cases h24 : h ≤ 25
  · exact ⟨_,_,by omega,h24,cBase_24⟩
  by_cases h26 : h ≤ 27
  · exact ⟨_,_,by omega,h26,cBase_26⟩
  by_cases h28 : h ≤ 29
  · exact ⟨_,_,by omega,h28,cBase_28⟩
  by_cases h30 : h ≤ 31
  · exact ⟨_,_,by omega,h30,cBase_30⟩
  by_cases h32 : h ≤ 32
  · exact ⟨_,_,by omega,h32,cBase_32⟩
  by_cases h33 : h ≤ 33
  · exact ⟨_,_,by omega,h33,cBase_33⟩
  by_cases h34 : h ≤ 34
  · exact ⟨_,_,by omega,h34,cBase_34⟩
  by_cases h35 : h ≤ 35
  · exact ⟨_,_,by omega,h35,cBase_35⟩
  by_cases h36 : h ≤ 37
  · exact ⟨_,_,by omega,h36,cBase_36⟩
  by_cases h38 : h ≤ 40
  · exact ⟨_,_,by omega,h38,cBase_38⟩
  by_cases h41 : h ≤ 49
  · exact ⟨_,_,by omega,h41,cBase_41⟩
  exact ⟨_,_,by omega, by omega,cBase_50⟩

end ShortBound.Mid

end
end Conjectures.Erdos272

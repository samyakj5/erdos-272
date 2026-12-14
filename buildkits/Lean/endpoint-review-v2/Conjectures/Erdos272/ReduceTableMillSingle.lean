module

public import Conjectures.Erdos272.ReduceRange

/-! Kernel certificate for the separated covering estimate on 2000 to 2199 points. -/

@[expose] public section
namespace Conjectures.Erdos272
open Finset
noncomputable section
open scoped BigOperators

open scoped Classical
variable {n d e k b h t s m : ℕ} {S T U B C : Block} {F G A : Family} {x y z w : ℤ} {p : Pair}

namespace ShortBound.Mid

def policyMillSingle : Policy := ⟨2000, 2199, 173000, 173000, 15000, 84200, true⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

theorem cMillSingle_2 : Covers policyMillSingle 2 22 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cMillSingle_23 : Covers policyMillSingle 23 23 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cMillSingle_24 : Covers policyMillSingle 24 25 := by
  refine ⟨[(12756,1,2),
    (0,2,10)],?_⟩
  decide +kernel

theorem cMillSingle_26 : Covers policyMillSingle 26 27 := by
  refine ⟨[(28419,1,2),
    (14185,2,12),
    (394,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cMillSingle_28 : Covers policyMillSingle 28 29 := by
  refine ⟨[(45254,1,2),
    (27207,2,14),
    (16671,3,12),
    (7769,3,14),
    (0,4,12)],?_⟩
  decide +kernel

theorem cMillSingle_30 : Covers policyMillSingle 30 31 := by
  refine ⟨[(63263,1,2),
    (41305,2,12),
    (28907,3,14),
    (23324,3,12),
    (17465,4,12),
    (11700,4,14),
    (6380,4,14),
    (211,3,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cMillSingle_32 : Covers policyMillSingle 32 33 := by
  refine ⟨[(82444,1,2),
    (56939,2,7),
    (41436,3,12),
    (33078,4,14),
    (29130,4,14),
    (25820,4,16),
    (22832,4,18),
    (19886,4,21),
    (17383,5,18),
    (15106,5,16),
    (12768,5,16),
    (11007,4,14),
    (7443,4,14),
    (0,3,14)],?_⟩
  decide +kernel

theorem cMillSingle_34 : Covers policyMillSingle 34 35 := by
  refine ⟨[(87433,2,3),
    (61392,3,6),
    (47731,4,10),
    (40746,4,14),
    (36278,4,18),
    (31816,5,27),
    (28518,5,31),
    (25902,5,35),
    (23769,5,39),
    (21900,5,44),
    (20462,5,44),
    (18779,5,44),
    (16688,5,31),
    (14478,5,21),
    (11803,5,14),
    (5730,4,14),
    (0,3,7)],?_⟩
  decide +kernel

theorem cMillSingle_36 : Covers policyMillSingle 36 36 := by
  refine ⟨[(96504,2,3),
    (70254,3,5),
    (56275,4,9),
    (49896,4,12),
    (43492,5,21),
    (40013,5,24),
    (37780,5,27),
    (35727,5,39),
    (34394,5,44),
    (33563,5,44),
    (33006,5,44),
    (32580,6,44),
    (32305,6,44),
    (32057,6,44),
    (31892,6,44),
    (31778,6,44),
    (31708,6,44),
    (31669,6,44),
    (31627,6,44),
    (31602,6,44),
    (31586,6,44),
    (31578,6,44),
    (31573,6,44),
    (31568,6,44),
    (31565,6,44),
    (31564,6,44),
    (31560,6,44),
    (31557,6,44),
    (31555,6,44),
    (31554,6,44),
    (31441,6,50),
    (31319,6,50),
    (31242,6,50),
    (31196,6,50),
    (31166,6,50),
    (31138,6,50),
    (31121,6,50),
    (31110,6,50),
    (31102,6,50),
    (31097,6,50),
    (31095,6,50),
    (31090,6,50),
    (31087,6,50),
    (31086,6,50),
    (31085,6,50),
    (31084,6,50),
    (30834,6,57),
    (30668,6,57),
    (30474,6,57),
    (30442,5,50),
    (30405,5,50),
    (30359,5,50),
    (30300,5,50),
    (30215,5,50),
    (30106,5,50),
    (29915,5,50),
    (29660,5,50),
    (29628,6,44),
    (29584,6,44),
    (29536,6,44),
    (29470,6,44),
    (29388,6,44),
    (29286,6,44),
    (29164,6,44),
    (29025,5,44),
    (28798,5,44),
    (28502,5,44),
    (28127,5,44),
    (27584,5,44),
    (26867,5,44),
    (25837,5,44),
    (24362,5,44),
    (22255,5,44),
    (19519,5,31),
    (17103,5,14),
    (12275,5,14),
    (2622,4,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cMillSingle_37 : Covers policyMillSingle 37 37 := by
  refine ⟨[(95535,2,3),
    (69276,3,5),
    (54574,4,9),
    (47104,5,12),
    (41255,5,21),
    (37608,5,27),
    (34752,5,39),
    (32989,5,44),
    (31738,5,44),
    (30217,5,44),
    (28532,5,39),
    (26299,5,39),
    (23339,5,39),
    (20651,5,21),
    (16949,5,14),
    (10993,4,14),
    (730,4,10),
    (0,1,2)],?_⟩
  decide +kernel

theorem cMillSingle_38 : Covers policyMillSingle 38 38 := by
  refine ⟨[(107110,2,3),
    (75097,4,5),
    (62923,4,9),
    (56669,5,10),
    (51840,5,18),
    (48502,5,27),
    (46345,5,39),
    (44679,6,44),
    (43812,6,44),
    (43388,6,44),
    (42939,6,44),
    (42504,6,44),
    (42052,6,44),
    (41543,6,44),
    (41019,6,44),
    (40489,6,44),
    (39939,6,44),
    (39288,6,44),
    (38595,6,44),
    (37880,6,44),
    (37074,6,44),
    (36193,6,44),
    (35171,6,44),
    (33984,6,44),
    (32579,6,44),
    (30779,6,44),
    (28599,6,35),
    (25550,5,35),
    (21975,5,21),
    (17243,5,14),
    (9707,4,14),
    (0,4,8)],?_⟩
  decide +kernel

theorem cMillSingle_39 : Covers policyMillSingle 39 39 := by
  refine ⟨[(106302,2,3),
    (73981,4,5),
    (61715,4,9),
    (55272,5,10),
    (50400,5,18),
    (47098,5,27),
    (44211,6,39),
    (41720,6,39),
    (39414,6,35),
    (36981,6,35),
    (34071,6,39),
    (31047,6,31),
    (28119,5,21),
    (24622,5,18),
    (19834,5,14),
    (12072,5,12),
    (0,4,10)],?_⟩
  decide +kernel

theorem cMillSingle_40 : Covers policyMillSingle 40 41 := by
  refine ⟨[(105198,3,3),
    (81659,4,5),
    (70152,5,8),
    (63505,5,14),
    (58896,6,21),
    (56456,6,27),
    (53838,6,35),
    (51455,6,35),
    (49297,6,35),
    (47273,6,35),
    (45130,6,39),
    (42917,6,39),
    (40458,6,35),
    (37862,6,27),
    (34443,6,27),
    (30616,6,21),
    (27331,5,16),
    (22821,5,14),
    (16552,5,10),
    (6346,4,12),
    (0,3,5)],?_⟩
  decide +kernel

theorem cMillSingle_42 : Covers policyMillSingle 42 49 := by
  refine ⟨[(138221,4,3),
    (124719,6,7),
    (112852,6,10),
    (104447,7,12),
    (97659,7,16),
    (93244,7,16),
    (88732,7,21),
    (84294,7,27),
    (80429,7,27),
    (77149,7,27),
    (74104,7,27),
    (71437,7,27),
    (68579,7,31),
    (66160,7,27),
    (63887,7,27),
    (61911,6,27),
    (59836,6,27),
    (57487,6,31),
    (55270,6,27),
    (52902,6,27),
    (50313,6,27),
    (47417,6,27),
    (44808,6,21),
    (41547,6,24),
    (37334,6,27),
    (33430,6,18),
    (29179,6,16),
    (25566,5,10),
    (20196,5,10),
    (12043,5,10),
    (565,4,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem cMillSingle_50 : Covers policyMillSingle 50 87 := by
  refine ⟨[(150404,6,2),
    (129980,7,3),
    (115178,7,7),
    (96380,7,7),
    (82385,7,9),
    (73734,7,7),
    (65835,7,9),
    (59041,7,10),
    (53450,6,12),
    (48540,6,12),
    (43372,6,14),
    (38535,6,14),
    (33943,6,14),
    (29512,6,14),
    (24829,6,12),
    (19703,5,12),
    (13018,5,12),
    (4080,4,14),
    (100,2,5),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableMillSingle : Table policyMillSingle := by
  intro h hh hm
  change 25*h ≤ 2199 at hm
  by_cases h2 : h ≤ 22
  · exact ⟨_,_,by omega,h2,cMillSingle_2⟩
  by_cases h23 : h ≤ 23
  · exact ⟨_,_,by omega,h23,cMillSingle_23⟩
  by_cases h24 : h ≤ 25
  · exact ⟨_,_,by omega,h24,cMillSingle_24⟩
  by_cases h26 : h ≤ 27
  · exact ⟨_,_,by omega,h26,cMillSingle_26⟩
  by_cases h28 : h ≤ 29
  · exact ⟨_,_,by omega,h28,cMillSingle_28⟩
  by_cases h30 : h ≤ 31
  · exact ⟨_,_,by omega,h30,cMillSingle_30⟩
  by_cases h32 : h ≤ 33
  · exact ⟨_,_,by omega,h32,cMillSingle_32⟩
  by_cases h34 : h ≤ 35
  · exact ⟨_,_,by omega,h34,cMillSingle_34⟩
  by_cases h36 : h ≤ 36
  · exact ⟨_,_,by omega,h36,cMillSingle_36⟩
  by_cases h37 : h ≤ 37
  · exact ⟨_,_,by omega,h37,cMillSingle_37⟩
  by_cases h38 : h ≤ 38
  · exact ⟨_,_,by omega,h38,cMillSingle_38⟩
  by_cases h39 : h ≤ 39
  · exact ⟨_,_,by omega,h39,cMillSingle_39⟩
  by_cases h40 : h ≤ 41
  · exact ⟨_,_,by omega,h40,cMillSingle_40⟩
  by_cases h42 : h ≤ 49
  · exact ⟨_,_,by omega,h42,cMillSingle_42⟩
  exact ⟨_,_,by omega, by omega,cMillSingle_50⟩

end ShortBound.Mid

end
end Conjectures.Erdos272

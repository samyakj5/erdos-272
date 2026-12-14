module

public import Conjectures.Erdos272.ReachCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1250 through 1499 with witness sizes from 2 to 89. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policySolo1250k2 : Mid.Policy := ⟨1250, 1499, 0, 0, 14428, 81400, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo1250k2_2 : Covers policySolo1250k2 2 17 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_18 : Covers policySolo1250k2 18 19 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_20 : Covers policySolo1250k2 20 21 := by
  refine ⟨[(15400,1,2),
    (6126,2,6),
    (3896,2,6),
    (0,2,9)],?_⟩
  decide +kernel

theorem cSolo1250k2_22 : Covers policySolo1250k2 22 23 := by
  refine ⟨[(33800,1,2),
    (26222,2,4),
    (15314,2,6),
    (9395,3,6),
    (0,3,9)],?_⟩
  decide +kernel

theorem cSolo1250k2_24 : Covers policySolo1250k2 24 27 := by
  refine ⟨[(75400,1,2),
    (51637,2,4),
    (42661,3,4),
    (30548,3,6),
    (26311,3,6),
    (18352,3,9),
    (12102,4,9),
    (3246,4,14),
    (0,3,14)],?_⟩
  decide +kernel

theorem cSolo1250k2_28 : Covers policySolo1250k2 28 31 := by
  refine ⟨[(123400,1,2),
    (98951,2,2),
    (88320,3,2),
    (86327,3,2),
    (59591,3,4),
    (49418,4,4),
    (38148,4,6),
    (33353,5,6),
    (25333,5,9),
    (16621,5,14),
    (9062,5,21),
    (4603,4,21),
    (1552,2,14),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_32 : Covers policySolo1250k2 32 33 := by
  refine ⟨[(149800,1,2),
    (107749,2,2),
    (88024,3,2),
    (81629,4,2),
    (54360,4,4),
    (45535,5,4),
    (35178,5,6),
    (26137,5,9),
    (18471,5,14),
    (12490,6,14),
    (6010,4,14),
    (0,3,9)],?_⟩
  decide +kernel

theorem cSolo1250k2_34 : Covers policySolo1250k2 34 35 := by
  refine ⟨[(122555,2,2),
    (96880,3,2),
    (86280,4,2),
    (83433,5,2),
    (59847,4,4),
    (50275,5,4),
    (41018,5,6),
    (33058,5,9),
    (27565,6,9),
    (21369,6,21),
    (15477,5,14),
    (8245,4,14),
    (1638,3,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_36 : Covers policySolo1250k2 36 39 := by
  refine ⟨[(151875,2,2),
    (112060,4,2),
    (98316,5,2),
    (95900,5,2),
    (74070,5,4),
    (63780,6,4),
    (57545,6,6),
    (53351,6,6),
    (46580,6,14),
    (42094,7,14),
    (37510,6,32),
    (33876,5,21),
    (29174,5,21),
    (24922,5,14),
    (18486,5,14),
    (11876,4,14),
    (5614,4,9),
    (1041,3,6),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_40 : Covers policySolo1250k2 40 46 := by
  refine ⟨[(149509,4,2),
    (128591,6,2),
    (125927,7,2),
    (113327,6,4),
    (99977,7,4),
    (93835,6,4),
    (88016,6,4),
    (82022,6,4),
    (77243,6,4),
    (66841,6,9),
    (59114,6,9),
    (54724,6,6),
    (47155,5,14),
    (40649,5,14),
    (34780,5,9),
    (29082,5,9),
    (23437,5,9),
    (14216,5,14),
    (7970,4,9),
    (5325,3,6),
    (328,3,6),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_47 : Covers policySolo1250k2 47 54 := by
  refine ⟨[(157402,4,2),
    (124680,6,2),
    (107340,6,2),
    (95137,6,2),
    (88281,6,2),
    (84412,6,2),
    (66686,5,4),
    (54748,5,4),
    (46912,5,4),
    (41605,5,4),
    (37845,5,4),
    (29313,5,6),
    (22372,5,6),
    (16677,5,6),
    (12428,4,6),
    (7916,4,6),
    (3482,3,6),
    (1410,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_55 : Covers policySolo1250k2 55 64 := by
  refine ⟨[(155488,3,2),
    (110202,5,2),
    (85331,5,2),
    (72339,5,2),
    (64823,6,2),
    (61576,6,2),
    (45155,5,4),
    (35759,5,4),
    (30071,5,4),
    (26525,5,4),
    (18807,5,6),
    (14221,4,6),
    (10213,4,6),
    (6327,4,6),
    (2846,3,6),
    (1760,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_65 : Covers policySolo1250k2 65 75 := by
  refine ⟨[(134246,3,2),
    (94905,4,2),
    (67843,5,2),
    (56899,5,2),
    (51817,6,2),
    (39728,4,4),
    (30904,5,4),
    (26310,5,4),
    (19444,5,6),
    (13212,4,9),
    (6430,4,14),
    (1708,3,14),
    (94,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_76 : Covers policySolo1250k2 76 88 := by
  refine ⟨[(110825,3,2),
    (64771,4,2),
    (46141,4,2),
    (37242,5,2),
    (34026,5,2),
    (21903,4,4),
    (15316,4,4),
    (11581,4,4),
    (6684,3,6),
    (2364,3,6),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo1250k2_89 : Covers policySolo1250k2 89 89 := by
  refine ⟨[(118770,2,2),
    (63105,3,2),
    (39662,3,2),
    (27092,4,2),
    (22360,4,2),
    (20454,4,2),
    (10841,3,4),
    (4882,3,4),
    (3692,1,2),
    (561,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSolo1250k2 : Table policySolo1250k2 2 89 := by
  intro h hh hm
  by_cases h2 : h ≤ 17
  · exact ⟨_,_,by omega,h2,cSolo1250k2_2⟩
  by_cases h18 : h ≤ 19
  · exact ⟨_,_,by omega,h18,cSolo1250k2_18⟩
  by_cases h20 : h ≤ 21
  · exact ⟨_,_,by omega,h20,cSolo1250k2_20⟩
  by_cases h22 : h ≤ 23
  · exact ⟨_,_,by omega,h22,cSolo1250k2_22⟩
  by_cases h24 : h ≤ 27
  · exact ⟨_,_,by omega,h24,cSolo1250k2_24⟩
  by_cases h28 : h ≤ 31
  · exact ⟨_,_,by omega,h28,cSolo1250k2_28⟩
  by_cases h32 : h ≤ 33
  · exact ⟨_,_,by omega,h32,cSolo1250k2_32⟩
  by_cases h34 : h ≤ 35
  · exact ⟨_,_,by omega,h34,cSolo1250k2_34⟩
  by_cases h36 : h ≤ 39
  · exact ⟨_,_,by omega,h36,cSolo1250k2_36⟩
  by_cases h40 : h ≤ 46
  · exact ⟨_,_,by omega,h40,cSolo1250k2_40⟩
  by_cases h47 : h ≤ 54
  · exact ⟨_,_,by omega,h47,cSolo1250k2_47⟩
  by_cases h55 : h ≤ 64
  · exact ⟨_,_,by omega,h55,cSolo1250k2_55⟩
  by_cases h65 : h ≤ 75
  · exact ⟨_,_,by omega,h65,cSolo1250k2_65⟩
  by_cases h76 : h ≤ 88
  · exact ⟨_,_,by omega,h76,cSolo1250k2_76⟩
  exact ⟨_,_,by omega,by omega,cSolo1250k2_89⟩

end Conjectures.Erdos272.ShortBound.Reach

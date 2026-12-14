module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1759 with witness sizes from 2 to 70. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policySolo : Mid.Policy := ⟨1500, 1759, 0, 0, 18323, 84000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo_2 : Covers policySolo 2 17 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSolo_18 : Covers policySolo 18 21 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem cSolo_22 : Covers policySolo 22 23 := by
  refine ⟨[(13722,1,2),
    (9025,2,4),
    (0,2,6)],?_⟩
  decide +kernel

theorem cSolo_24 : Covers policySolo 24 27 := by
  refine ⟨[(49071,1,2),
    (30292,2,4),
    (23945,3,4),
    (10318,3,6),
    (5418,4,6),
    (0,3,9)],?_⟩
  decide +kernel

theorem cSolo_28 : Covers policySolo 28 31 := by
  refine ⟨[(89868,1,2),
    (70847,2,2),
    (66397,3,2),
    (37766,3,4),
    (29770,4,4),
    (16401,4,6),
    (11395,5,6),
    (751,5,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo_32 : Covers policySolo 32 37 := by
  refine ⟨[(114022,2,2),
    (89039,3,2),
    (80903,4,2),
    (52849,4,4),
    (43399,5,4),
    (32296,5,6),
    (23233,5,9),
    (12866,6,14),
    (4623,6,21),
    (1395,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo_38 : Covers policySolo 38 43 := by
  refine ⟨[(148427,2,2),
    (103677,4,2),
    (88349,5,2),
    (84365,6,2),
    (61856,5,4),
    (52803,6,4),
    (44373,6,6),
    (34393,7,14),
    (30731,5,9),
    (26655,5,9),
    (18589,5,14),
    (12363,5,9),
    (4473,4,9),
    (0,2,6)],?_⟩
  decide +kernel

theorem cSolo_44 : Covers policySolo 44 51 := by
  refine ⟨[(135723,4,2),
    (112463,6,2),
    (101365,7,2),
    (83731,6,4),
    (68475,6,4),
    (57323,6,4),
    (49529,6,4),
    (44064,6,4),
    (40132,6,4),
    (31678,5,6),
    (23826,5,6),
    (16625,5,6),
    (10453,4,6),
    (4564,3,6),
    (882,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo_52 : Covers policySolo 52 60 := by
  refine ⟨[(143676,4,2),
    (109769,5,2),
    (84036,6,2),
    (70228,6,2),
    (63325,6,2),
    (59910,6,2),
    (41704,5,4),
    (29908,5,4),
    (21734,5,4),
    (16527,4,4),
    (11843,4,4),
    (7382,4,4),
    (2715,3,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem cSolo_61 : Covers policySolo 61 70 := by
  refine ⟨[(135145,3,2),
    (89652,4,2),
    (56109,5,2),
    (40572,5,2),
    (33111,5,2),
    (29358,5,2),
    (27397,5,2),
    (11113,4,4),
    (3333,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSolo : Table policySolo 2 70 := by
  intro h hh hm
  by_cases h2 : h ≤ 17
  · exact ⟨_,_,by omega,h2,cSolo_2⟩
  by_cases h18 : h ≤ 21
  · exact ⟨_,_,by omega,h18,cSolo_18⟩
  by_cases h22 : h ≤ 23
  · exact ⟨_,_,by omega,h22,cSolo_22⟩
  by_cases h24 : h ≤ 27
  · exact ⟨_,_,by omega,h24,cSolo_24⟩
  by_cases h28 : h ≤ 31
  · exact ⟨_,_,by omega,h28,cSolo_28⟩
  by_cases h32 : h ≤ 37
  · exact ⟨_,_,by omega,h32,cSolo_32⟩
  by_cases h38 : h ≤ 43
  · exact ⟨_,_,by omega,h38,cSolo_38⟩
  by_cases h44 : h ≤ 51
  · exact ⟨_,_,by omega,h44,cSolo_44⟩
  by_cases h52 : h ≤ 60
  · exact ⟨_,_,by omega,h52,cSolo_52⟩
  exact ⟨_,_,by omega,by omega,cSolo_61⟩

end Conjectures.Erdos272.ShortBound.Probe

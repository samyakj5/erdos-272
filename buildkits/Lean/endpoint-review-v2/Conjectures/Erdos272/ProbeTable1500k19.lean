module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1759 with witness sizes from 19 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1500k19 : Mid.Policy := ⟨1500, 1759, 0, 0, 18323, 92473, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1500k19 : WorstPoint.checkGains 19 50751 1500 260 = true := by decide +kernel

theorem c1500k19_19 : Covers policy1500k19 19 19 := by
  refine ⟨[(154009,1,2),
    (136349,2,2),
    (135169,2,2),
    (108091,2,4),
    (89203,3,4),
    (80977,3,4),
    (75463,3,4),
    (65592,3,6),
    (62428,3,6),
    (58944,3,6),
    (51802,3,9),
    (46648,4,9),
    (39115,4,14),
    (30837,4,21),
    (25085,4,21),
    (20978,4,21),
    (18025,4,14),
    (11816,4,32),
    (6152,4,21),
    (1142,4,21),
    (0,1,2)],?_⟩
  decide +kernel

theorem c1500k19_20 : Covers policy1500k19 20 20 := by
  refine ⟨[(149725,2,2),
    (140381,3,2),
    (104389,3,4),
    (91602,3,4),
    (85320,3,4),
    (80710,3,4),
    (68039,4,6),
    (63861,4,6),
    (53231,4,9),
    (45454,4,14),
    (36907,4,21),
    (32113,4,21),
    (27492,4,32),
    (24757,5,21),
    (20726,5,32),
    (16036,5,32),
    (12529,5,21),
    (7545,5,21),
    (0,5,32)],?_⟩
  decide +kernel

theorem c1500k19_21 : Covers policy1500k19 21 21 := by
  refine ⟨[(158341,2,2),
    (144898,3,2),
    (141724,3,2),
    (108599,3,4),
    (92942,4,4),
    (86331,4,4),
    (82142,4,4),
    (70574,4,6),
    (66990,4,6),
    (57937,4,9),
    (47909,4,21),
    (42544,4,21),
    (37756,5,21),
    (32819,5,32),
    (29163,5,32),
    (26668,5,32),
    (24613,5,32),
    (22600,5,32),
    (20446,5,32),
    (18074,5,32),
    (15352,5,32),
    (13283,5,32),
    (10957,5,21),
    (8758,5,21),
    (3979,5,32),
    (1435,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem table1500k19 : Table policy1500k19 19 21 := by
  intro h hh hm
  by_cases h19 : h ≤ 19
  · exact ⟨_,_,by omega,h19,c1500k19_19⟩
  by_cases h20 : h ≤ 20
  · exact ⟨_,_,by omega,h20,c1500k19_20⟩
  exact ⟨_,_,by omega,by omega,c1500k19_21⟩

end Conjectures.Erdos272.ShortBound.Probe

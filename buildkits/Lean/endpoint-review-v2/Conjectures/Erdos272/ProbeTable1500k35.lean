module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1759 with witness sizes from 35 to 70. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1500k35 : Mid.Policy := ⟨1500, 1759, 0, 0, 18323, 96705, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1500k35 : WorstPoint.checkGains 35 80522 1500 260 = true := by decide +kernel

theorem c1500k35_35 : Covers policy1500k35 35 41 := by
  refine ⟨[(177381,5,2),
    (162672,6,2),
    (153505,6,2),
    (146073,6,2),
    (141178,6,2),
    (137955,6,2),
    (115499,6,4),
    (113188,6,2),
    (89863,6,4),
    (68174,5,4),
    (46578,5,4),
    (25218,5,4),
    (3174,4,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem c1500k35_42 : Covers policy1500k35 42 49 := by
  refine ⟨[(140676,4,2),
    (96834,5,2),
    (61620,5,2),
    (39836,4,2),
    (21389,4,2),
    (4551,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem c1500k35_50 : Covers policy1500k35 50 58 := by
  refine ⟨[(124772,3,2),
    (60616,4,2),
    (23008,3,2),
    (0,2,2)],?_⟩
  decide +kernel

theorem c1500k35_59 : Covers policy1500k35 59 68 := by
  refine ⟨[(88880,3,2),
    (22843,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem c1500k35_69 : Covers policy1500k35 69 70 := by
  refine ⟨[(100940,2,2),
    (11450,3,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem table1500k35 : Table policy1500k35 35 70 := by
  intro h hh hm
  by_cases h35 : h ≤ 41
  · exact ⟨_,_,by omega,h35,c1500k35_35⟩
  by_cases h42 : h ≤ 49
  · exact ⟨_,_,by omega,h42,c1500k35_42⟩
  by_cases h50 : h ≤ 58
  · exact ⟨_,_,by omega,h50,c1500k35_50⟩
  by_cases h59 : h ≤ 68
  · exact ⟨_,_,by omega,h59,c1500k35_59⟩
  exact ⟨_,_,by omega,by omega,c1500k35_69⟩

end Conjectures.Erdos272.ShortBound.Probe

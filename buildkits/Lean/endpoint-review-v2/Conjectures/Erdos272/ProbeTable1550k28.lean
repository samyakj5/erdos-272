module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1550 through 1629 with witness sizes from 28 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1550k28 : Mid.Policy := ⟨1550, 1629, 0, 0, 17017, 96085, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1550k28 : WorstPoint.checkGains 28 70920 1550 80 = true := by decide +kernel

theorem c1550k28_28 : Covers policy1550k28 28 28 := by
  refine ⟨[(160418,4,2),
    (147069,5,2),
    (143954,5,2),
    (115763,5,4),
    (100261,6,4),
    (95496,6,4),
    (84823,6,6),
    (72007,6,14),
    (66899,6,14),
    (61453,7,21),
    (57213,7,32),
    (53873,5,32),
    (50626,5,21),
    (45868,5,21),
    (40619,5,14),
    (33223,5,14),
    (23125,5,9),
    (13987,4,6),
    (10328,3,4),
    (1576,3,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem c1550k28_29 : Covers policy1550k28 29 29 := by
  refine ⟨[(165775,4,2),
    (147843,6,2),
    (144975,6,2),
    (115539,6,4),
    (103219,6,4),
    (99434,6,4),
    (89792,6,6),
    (80850,7,9),
    (72934,7,14),
    (67526,6,21),
    (62203,5,21),
    (55304,5,21),
    (48279,5,14),
    (37859,5,14),
    (30165,5,6),
    (20758,4,6),
    (16780,4,4),
    (9872,4,4),
    (1157,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem table1550k28 : Table policy1550k28 28 29 := by
  intro h hh hm
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,c1550k28_28⟩
  exact ⟨_,_,by omega,by omega,c1550k28_29⟩

end Conjectures.Erdos272.ShortBound.Probe

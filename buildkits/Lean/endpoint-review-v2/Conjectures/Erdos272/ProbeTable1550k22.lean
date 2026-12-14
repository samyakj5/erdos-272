module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1550 through 1629 with witness sizes from 22 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1550k22 : Mid.Policy := ⟨1550, 1629, 0, 0, 17017, 94178, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1550k22 : WorstPoint.checkGains 22 58490 1550 80 = true := by decide +kernel

theorem c1550k22_22 : Covers policy1550k22 22 22 := by
  refine ⟨[(225186,1,1),
    (122532,2,1),
    (79966,3,1),
    (52373,4,1),
    (39932,4,1),
    (28726,5,1),
    (20920,5,1),
    (13905,5,1),
    (6687,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem c1550k22_23 : Covers policy1550k22 23 23 := by
  refine ⟨[(135277,2,1),
    (95030,3,1),
    (62461,4,1),
    (49862,4,1),
    (37743,5,1),
    (30197,5,1),
    (25252,5,1),
    (20464,6,1),
    (14932,6,1),
    (3842,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem table1550k22 : Table policy1550k22 22 23 := by
  intro h hh hm
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,c1550k22_22⟩
  exact ⟨_,_,by omega,by omega,c1550k22_23⟩

end Conjectures.Erdos272.ShortBound.Probe

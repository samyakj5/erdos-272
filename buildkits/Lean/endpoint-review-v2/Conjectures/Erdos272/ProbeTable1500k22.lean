module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1549 with witness sizes from 22 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1500k22 : Mid.Policy := ⟨1500, 1549, 0, 0, 17285, 94491, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1500k22 : WorstPoint.checkGains 22 57812 1500 50 = true := by decide +kernel

theorem c1500k22_22 : Covers policy1500k22 22 22 := by
  refine ⟨[(235741,1,1),
    (127214,2,1),
    (89978,3,1),
    (58312,4,1),
    (45107,4,1),
    (33729,5,1),
    (26178,5,1),
    (20294,5,1),
    (14645,5,1),
    (6837,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem c1500k22_23 : Covers policy1500k22 23 23 := by
  refine ⟨[(140172,2,1),
    (98470,3,1),
    (65988,4,1),
    (48114,5,1),
    (38505,5,1),
    (32526,5,1),
    (28731,5,1),
    (25097,6,1),
    (21228,6,1),
    (17758,5,0),
    (9950,4,0),
    (4259,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem table1500k22 : Table policy1500k22 22 23 := by
  intro h hh hm
  by_cases h22 : h ≤ 22
  · exact ⟨_,_,by omega,h22,c1500k22_22⟩
  exact ⟨_,_,by omega,by omega,c1500k22_23⟩

end Conjectures.Erdos272.ShortBound.Probe

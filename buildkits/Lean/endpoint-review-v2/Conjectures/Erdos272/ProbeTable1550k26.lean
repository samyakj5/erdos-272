module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1550 through 1629 with witness sizes from 26 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1550k26 : Mid.Policy := ⟨1550, 1629, 0, 0, 17017, 95494, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1550k26 : WorstPoint.checkGains 26 67064 1550 80 = true := by decide +kernel

theorem c1550k26_26 : Covers policy1550k26 26 26 := by
  refine ⟨[(177061,2,1),
    (122217,3,1),
    (89310,4,1),
    (65415,5,1),
    (52145,6,1),
    (44947,6,1),
    (40936,6,1),
    (37676,5,0),
    (32160,5,0),
    (22576,5,0),
    (5851,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem c1550k26_27 : Covers policy1550k26 27 27 := by
  refine ⟨[(135163,3,1),
    (104182,4,1),
    (75608,5,1),
    (59953,6,1),
    (52542,6,1),
    (48191,6,0),
    (42676,5,0),
    (34160,5,0),
    (20238,5,0),
    (4173,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem table1550k26 : Table policy1550k26 26 27 := by
  intro h hh hm
  by_cases h26 : h ≤ 26
  · exact ⟨_,_,by omega,h26,c1550k26_26⟩
  exact ⟨_,_,by omega,by omega,c1550k26_27⟩

end Conjectures.Erdos272.ShortBound.Probe

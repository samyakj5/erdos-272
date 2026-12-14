module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1550 through 1629 with witness sizes from 24 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1550k24 : Mid.Policy := ⟨1550, 1629, 0, 0, 17017, 94857, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1550k24 : WorstPoint.checkGains 24 62914 1550 80 = true := by decide +kernel

theorem c1550k24_24 : Covers policy1550k24 24 24 := by
  refine ⟨[(148198,2,1),
    (103303,3,1),
    (69756,4,1),
    (50435,5,1),
    (40754,5,1),
    (35174,5,1),
    (29646,6,1),
    (25554,6,1),
    (21863,6,1),
    (15851,4,0),
    (333,4,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem c1550k24_25 : Covers policy1550k24 25 25 := by
  refine ⟨[(162633,2,1),
    (112997,3,1),
    (78777,4,1),
    (58126,5,1),
    (48823,5,1),
    (40869,6,1),
    (35797,6,1),
    (32581,6,1),
    (30165,5,0),
    (25735,5,0),
    (19244,4,0),
    (3834,4,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem table1550k24 : Table policy1550k24 24 25 := by
  intro h hh hm
  by_cases h24 : h ≤ 24
  · exact ⟨_,_,by omega,h24,c1550k24_24⟩
  exact ⟨_,_,by omega,by omega,c1550k24_25⟩

end Conjectures.Erdos272.ShortBound.Probe

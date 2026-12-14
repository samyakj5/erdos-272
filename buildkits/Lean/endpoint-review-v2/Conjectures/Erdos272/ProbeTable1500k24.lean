module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1549 with witness sizes from 24 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1500k24 : Mid.Policy := ⟨1500, 1549, 0, 0, 17285, 95195, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1500k24 : WorstPoint.checkGains 24 62173 1500 50 = true := by decide +kernel

theorem c1500k24_24 : Covers policy1500k24 24 24 := by
  refine ⟨[(154106,2,1),
    (107350,3,1),
    (73629,4,1),
    (54278,5,1),
    (44760,5,1),
    (39531,5,1),
    (34315,6,1),
    (30786,6,1),
    (27976,6,1),
    (25275,5,0),
    (19818,5,0),
    (8558,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem c1500k24_25 : Covers policy1500k24 25 25 := by
  refine ⟨[(168879,2,1),
    (117083,3,1),
    (83257,4,1),
    (61916,5,1),
    (52749,5,1),
    (45072,6,1),
    (40618,6,1),
    (37651,6,1),
    (35784,6,1),
    (33482,5,0),
    (29175,5,0),
    (21170,5,0),
    (6329,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem table1500k24 : Table policy1500k24 24 25 := by
  intro h hh hm
  by_cases h24 : h ≤ 24
  · exact ⟨_,_,by omega,h24,c1500k24_24⟩
  exact ⟨_,_,by omega,by omega,c1500k24_25⟩

end Conjectures.Erdos272.ShortBound.Probe

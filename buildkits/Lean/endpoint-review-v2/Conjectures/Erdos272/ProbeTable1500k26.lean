module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1549 with witness sizes from 26 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1500k26 : Mid.Policy := ⟨1500, 1549, 0, 0, 17285, 95851, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1500k26 : WorstPoint.checkGains 26 66240 1500 50 = true := by decide +kernel

theorem c1500k26_26 : Covers policy1500k26 26 26 := by
  refine ⟨[(183938,2,1),
    (127047,3,1),
    (100030,4,1),
    (71941,5,1),
    (57369,6,1),
    (50063,6,1),
    (45899,6,1),
    (42746,5,0),
    (37872,5,0),
    (29899,5,0),
    (19171,4,0),
    (3245,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem c1500k26_27 : Covers policy1500k26 27 27 := by
  refine ⟨[(139502,3,1),
    (107993,4,1),
    (79598,5,1),
    (63882,6,1),
    (56792,6,1),
    (52249,5,0),
    (45539,5,0),
    (35677,5,0),
    (24275,4,0),
    (2497,4,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem table1500k26 : Table policy1500k26 26 27 := by
  intro h hh hm
  by_cases h26 : h ≤ 26
  · exact ⟨_,_,by omega,h26,c1500k26_26⟩
  exact ⟨_,_,by omega,by omega,c1500k26_27⟩

end Conjectures.Erdos272.ShortBound.Probe

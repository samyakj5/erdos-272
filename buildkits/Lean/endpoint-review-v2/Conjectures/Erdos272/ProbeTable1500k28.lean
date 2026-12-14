module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1549 with witness sizes from 28 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1500k28 : Mid.Policy := ⟨1500, 1549, 0, 0, 17285, 96459, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1500k28 : WorstPoint.checkGains 28 70004 1500 50 = true := by decide +kernel

theorem c1500k28_28 : Covers policy1500k28 28 29 := by
  refine ⟨[(175623,4,2),
    (159802,6,2),
    (130939,5,4),
    (122165,6,4),
    (114958,6,4),
    (111200,6,4),
    (103089,6,6),
    (94207,6,9),
    (86716,6,14),
    (80325,7,21),
    (76056,7,32),
    (74135,7,32),
    (73066,6,32),
    (71857,6,32),
    (70343,6,32),
    (68617,6,32),
    (66215,6,32),
    (63925,5,32),
    (60601,5,32),
    (56213,5,32),
    (51454,5,21),
    (44825,5,21),
    (37109,5,14),
    (27341,5,9),
    (19245,4,6),
    (5509,4,6),
    (0,1,2)],?_⟩
  decide +kernel

theorem table1500k28 : Table policy1500k28 28 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,c1500k28_28⟩

end Conjectures.Erdos272.ShortBound.Probe

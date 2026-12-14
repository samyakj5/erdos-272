module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1199 with witness sizes from 28 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k28 : Mid.Policy := ⟨1100, 1199, 7, 5, 10500, 98136, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k28 : WorstPoint.checkGains 28 63406 1100 100 = true := by decide +kernel

theorem cBoth1100k28_28 : Covers policyBoth1100k28 28 30 := by
  refine ⟨[(198997,6,2),
    (172025,6,4),
    (165675,7,4),
    (157878,7,6),
    (146621,6,9),
    (138149,6,9),
    (127926,6,14),
    (120200,6,14),
    (110867,5,9),
    (105299,5,6),
    (98484,5,6),
    (91294,5,6),
    (83416,5,6),
    (77109,5,4),
    (70098,5,4),
    (62307,5,4),
    (53342,5,4),
    (43236,5,4),
    (33293,4,4),
    (20294,4,4),
    (3815,3,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableBoth1100k28 : Table policyBoth1100k28 28 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k28_28⟩

end Conjectures.Erdos272.ShortBound.Ascent

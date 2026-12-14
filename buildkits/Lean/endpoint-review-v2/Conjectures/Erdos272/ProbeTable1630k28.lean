module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1630 through 1759 with witness sizes from 28 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1630k28 : Mid.Policy := ⟨1630, 1759, 0, 0, 16570, 95517, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1630k28 : WorstPoint.checkGains 28 72162 1630 130 = true := by decide +kernel

theorem c1630k28_28 : Covers policy1630k28 28 28 := by
  refine ⟨[(153467,4,2),
    (139788,5,2),
    (137527,5,2),
    (108849,5,4),
    (92757,6,4),
    (86256,6,4),
    (76067,6,6),
    (68455,6,9),
    (60282,6,14),
    (54257,6,21),
    (49996,7,21),
    (47878,5,21),
    (44828,5,21),
    (40415,5,21),
    (35926,5,14),
    (30093,5,9),
    (20558,5,9),
    (12076,4,6),
    (8306,3,4),
    (2079,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem c1630k28_29 : Covers policy1630k28 29 29 := by
  refine ⟨[(158289,4,2),
    (142616,5,2),
    (137913,6,2),
    (108239,6,4),
    (95177,6,4),
    (90585,6,4),
    (80783,6,6),
    (73148,6,9),
    (64307,7,14),
    (57643,7,21),
    (52800,5,21),
    (47804,5,14),
    (40346,5,14),
    (32352,5,9),
    (24930,5,6),
    (15060,4,6),
    (9071,4,4),
    (1151,2,4),
    (0,1,2)],?_⟩
  decide +kernel

theorem table1630k28 : Table policy1630k28 28 29 := by
  intro h hh hm
  by_cases h28 : h ≤ 28
  · exact ⟨_,_,by omega,h28,c1630k28_28⟩
  exact ⟨_,_,by omega,by omega,c1630k28_29⟩

end Conjectures.Erdos272.ShortBound.Probe

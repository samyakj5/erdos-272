module

public import Conjectures.Erdos272.ReachCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1250 through 1499 with witness sizes from 28 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1250k28 : Mid.Policy := ⟨1250, 1499, 0, 0, 14428, 96062, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1250k28 : WorstPoint.checkGains 28 65537 1250 250 = true := by decide +kernel

theorem cBoth1250k28_28 : Covers policyBoth1250k28 28 29 := by
  refine ⟨[(187621,5,2),
    (182315,6,2),
    (179552,6,2),
    (149837,6,4),
    (146024,6,4),
    (133913,6,9),
    (127303,7,14),
    (123778,7,21),
    (118426,7,14),
    (112226,7,21),
    (108866,7,21),
    (105818,7,32),
    (104658,7,32),
    (103931,6,32),
    (103082,6,32),
    (102032,6,32),
    (100830,6,32),
    (99566,6,32),
    (98227,6,32),
    (96527,6,32),
    (94715,6,32),
    (92665,6,32),
    (90194,6,32),
    (87550,6,32),
    (84552,6,32),
    (80985,6,32),
    (76720,6,32),
    (73864,5,21),
    (70366,5,21),
    (65849,5,21),
    (59940,5,21),
    (52057,5,21),
    (43296,5,14),
    (37345,5,6),
    (28857,5,6),
    (17266,4,6),
    (9474,4,4),
    (0,2,4)],?_⟩
  decide +kernel

theorem cBoth1250k28_30 : Covers policyBoth1250k28 30 30 := by
  refine ⟨[(187000,5,2),
    (178352,6,2),
    (174347,7,2),
    (149597,6,4),
    (144063,7,4),
    (137734,7,6),
    (129230,7,9),
    (123041,6,14),
    (114633,6,9),
    (103940,6,9),
    (92406,6,9),
    (87765,5,6),
    (82667,5,6),
    (76878,5,6),
    (72817,6,4),
    (68992,5,4),
    (64531,5,4),
    (59545,5,4),
    (53909,5,4),
    (47566,5,4),
    (40395,5,4),
    (32139,5,4),
    (23275,4,4),
    (10497,4,4),
    (0,2,4)],?_⟩
  decide +kernel

theorem tableBoth1250k28 : Table policyBoth1250k28 28 30 := by
  intro h hh hm
  by_cases h28 : h ≤ 29
  · exact ⟨_,_,by omega,h28,cBoth1250k28_28⟩
  exact ⟨_,_,by omega,by omega,cBoth1250k28_30⟩

end Conjectures.Erdos272.ShortBound.Reach

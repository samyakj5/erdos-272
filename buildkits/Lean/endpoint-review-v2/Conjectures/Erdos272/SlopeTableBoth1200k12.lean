module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1319 with witness sizes from 12 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k12 : Mid.Policy := ⟨1200, 1319, 7, 5, 14567, 90485, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k12 : WorstPoint.checkGains 12 28867 1200 120 = true := by decide +kernel

theorem cBoth1200k12_12 : Covers policyBoth1200k12 12 12 := by
  refine ⟨[(23682,1,2),
    (15788,2,9),
    (11804,2,9),
    (9472,2,9),
    (1713,2,14),
    (0,2,14)],?_⟩
  decide +kernel

theorem cBoth1200k12_13 : Covers policyBoth1200k12 13 13 := by
  refine ⟨[(44515,1,2),
    (40422,2,6),
    (32662,2,9),
    (25121,2,9),
    (21501,2,9),
    (16242,2,14),
    (12454,2,14),
    (4695,2,21),
    (0,2,21)],?_⟩
  decide +kernel

theorem cBoth1200k12_14 : Covers policyBoth1200k12 14 14 := by
  refine ⟨[(66182,1,2),
    (57786,2,6),
    (49660,2,6),
    (46969,2,6),
    (40809,2,9),
    (38251,2,9),
    (33634,2,9),
    (27351,2,21),
    (22133,3,21),
    (15438,3,32),
    (7699,3,32),
    (0,3,21)],?_⟩
  decide +kernel

theorem cBoth1200k12_15 : Covers policyBoth1200k12 15 15 := by
  refine ⟨[(90349,1,2),
    (84084,2,4),
    (77611,2,4),
    (76075,2,4),
    (67003,2,6),
    (64051,2,6),
    (54490,2,9),
    (51339,2,9),
    (47626,2,14),
    (42539,2,21),
    (35580,3,21),
    (29163,3,32),
    (25413,3,21),
    (21912,3,32),
    (17946,3,32),
    (12915,3,32),
    (7963,3,21),
    (0,3,32)],?_⟩
  decide +kernel

theorem tableBoth1200k12 : Table policyBoth1200k12 12 15 := by
  intro h hh hm
  by_cases h12 : h ≤ 12
  · exact ⟨_,_,by omega,h12,cBoth1200k12_12⟩
  by_cases h13 : h ≤ 13
  · exact ⟨_,_,by omega,h13,cBoth1200k12_13⟩
  by_cases h14 : h ≤ 14
  · exact ⟨_,_,by omega,h14,cBoth1200k12_14⟩
  exact ⟨_,_,by omega,by omega,cBoth1200k12_15⟩

end Conjectures.Erdos272.ShortBound.Slope

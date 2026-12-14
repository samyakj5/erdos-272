module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1500 through 1759 with witness sizes from 16 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1500k16 : Mid.Policy := ⟨1500, 1759, 0, 0, 18323, 91391, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1500k16 : WorstPoint.checkGains 16 43137 1500 260 = true := by decide +kernel

theorem c1500k16_16 : Covers policy1500k16 16 16 := by
  refine ⟨[(83598,1,2),
    (68488,2,4),
    (64171,2,4),
    (55246,2,6),
    (48258,2,6),
    (42615,3,6),
    (35472,3,9),
    (26246,3,9),
    (21107,3,9),
    (13537,3,14),
    (7828,3,14),
    (0,3,21)],?_⟩
  decide +kernel

theorem c1500k16_17 : Covers policy1500k16 17 17 := by
  refine ⟨[(106067,1,2),
    (84656,2,4),
    (75066,2,4),
    (70606,3,4),
    (59142,3,6),
    (52307,3,6),
    (46020,3,6),
    (39463,3,9),
    (34022,3,9),
    (28583,3,9),
    (20868,3,21),
    (16325,3,14),
    (9226,3,21),
    (0,4,21)],?_⟩
  decide +kernel

theorem c1500k16_18 : Covers policy1500k16 18 18 := by
  refine ⟨[(129899,1,2),
    (100775,2,4),
    (90447,2,4),
    (79991,3,4),
    (73563,3,4),
    (71503,3,4),
    (61836,3,6),
    (55982,3,6),
    (50487,3,6),
    (44906,3,9),
    (37640,3,14),
    (31414,3,21),
    (24294,4,21),
    (18958,4,21),
    (14889,4,14),
    (6735,4,21),
    (0,4,21)],?_⟩
  decide +kernel

theorem table1500k16 : Table policy1500k16 16 18 := by
  intro h hh hm
  by_cases h16 : h ≤ 16
  · exact ⟨_,_,by omega,h16,c1500k16_16⟩
  by_cases h17 : h ≤ 17
  · exact ⟨_,_,by omega,h17,c1500k16_17⟩
  exact ⟨_,_,by omega,by omega,c1500k16_18⟩

end Conjectures.Erdos272.ShortBound.Probe

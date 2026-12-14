module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1630 through 1759 with witness sizes from 26 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1630k26 : Mid.Policy := ⟨1630, 1759, 0, 0, 16570, 94958, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1630k26 : WorstPoint.checkGains 26 68229 1630 130 = true := by decide +kernel

theorem c1630k26_26 : Covers policy1630k26 26 26 := by
  refine ⟨[(159115,3,2),
    (141175,4,2),
    (135493,5,2),
    (103120,5,4),
    (89023,5,4),
    (82499,5,4),
    (79152,5,4),
    (70947,5,6),
    (62683,5,9),
    (52439,6,14),
    (44896,6,21),
    (38810,6,32),
    (35278,6,32),
    (33428,6,32),
    (32226,6,32),
    (30913,5,32),
    (28659,5,32),
    (25765,5,21),
    (21937,4,14),
    (13705,4,14),
    (8517,4,6),
    (0,3,6)],?_⟩
  decide +kernel

theorem c1630k26_27 : Covers policy1630k26 27 27 := by
  refine ⟨[(166053,3,2),
    (141309,5,2),
    (136438,5,2),
    (105799,5,4),
    (92898,5,4),
    (84768,6,4),
    (73347,6,6),
    (64648,6,9),
    (55649,6,14),
    (49046,6,21),
    (45749,6,21),
    (42519,6,32),
    (40120,7,32),
    (38616,5,32),
    (36143,5,32),
    (31979,5,32),
    (25356,5,21),
    (19847,4,9),
    (16217,4,6),
    (8985,4,6),
    (5080,3,4),
    (3376,1,2),
    (0,1,2)],?_⟩
  decide +kernel

theorem table1630k26 : Table policy1630k26 26 27 := by
  intro h hh hm
  by_cases h26 : h ≤ 26
  · exact ⟨_,_,by omega,h26,c1630k26_26⟩
  exact ⟨_,_,by omega,by omega,c1630k26_27⟩

end Conjectures.Erdos272.ShortBound.Probe

module

public import Conjectures.Erdos272.ProbeCheck
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1630 through 1759 with witness sizes from 24 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Probe

def policy1630k24 : Mid.Policy := ⟨1630, 1759, 0, 0, 16570, 94351, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gain1630k24 : WorstPoint.checkGains 24 63959 1630 130 = true := by decide +kernel

theorem c1630k24_24 : Covers policy1630k24 24 24 := by
  refine ⟨[(148490,3,2),
    (135226,4,2),
    (101801,4,4),
    (88272,4,4),
    (78686,5,4),
    (73996,5,4),
    (70642,5,4),
    (62816,5,6),
    (57751,5,6),
    (51410,5,9),
    (43875,5,14),
    (39084,5,14),
    (34470,5,21),
    (28429,6,32),
    (24368,6,32),
    (20354,6,32),
    (16269,6,32),
    (8963,4,21),
    (0,3,9)],?_⟩
  decide +kernel

theorem c1630k24_25 : Covers policy1630k24 25 25 := by
  refine ⟨[(153644,3,2),
    (137377,4,2),
    (105600,4,4),
    (88077,5,4),
    (80277,5,4),
    (76400,5,4),
    (67380,5,6),
    (58551,5,9),
    (51081,5,14),
    (44937,6,14),
    (39134,6,21),
    (33682,6,32),
    (29932,6,32),
    (27579,6,32),
    (25811,6,32),
    (24330,6,32),
    (22356,5,32),
    (18237,4,32),
    (11346,4,14),
    (2191,3,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem table1630k24 : Table policy1630k24 24 25 := by
  intro h hh hm
  by_cases h24 : h ≤ 24
  · exact ⟨_,_,by omega,h24,c1630k24_24⟩
  exact ⟨_,_,by omega,by omega,c1630k24_25⟩

end Conjectures.Erdos272.ShortBound.Probe

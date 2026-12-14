module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 999 with witness sizes from 45 to 51. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k45 : Mid.Policy := ⟨900, 999, 8, 5, 12162, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo900k45_45 : Covers policySolo900k45 45 51 := by
  refine ⟨[(171220,3,2),
    (136554,5,2),
    (121355,5,2),
    (109147,5,2),
    (101753,5,2),
    (97567,5,2),
    (94845,6,2),
    (77943,5,4),
    (66597,5,4),
    (59598,5,4),
    (55330,5,4),
    (47991,5,6),
    (43051,5,6),
    (35156,5,9),
    (29148,5,9),
    (22029,5,14),
    (17203,4,14),
    (12484,4,14),
    (7647,4,14),
    (3456,3,14),
    (695,2,9),
    (0,1,2)],?_⟩
  decide +kernel

theorem tableSolo900k45 : Table policySolo900k45 45 51 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo900k45_45⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

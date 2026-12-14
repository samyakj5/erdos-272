module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 36 to 36. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b8n500k36 : Mid.Policy := ⟨500, 518, 36, 9, 18060, 81348, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b8n500k36_36 : Covers policyFir7b8n500k36 36 36 := by
  refine ⟨[(76652,1,1),
    (47215,2,998),
    (33293,3,998),
    (26624,4,998),
    (22641,4,998),
    (19186,5,998),
    (17453,5,998),
    (16542,5,998),
    (16194,4,0),
    (15778,4,0),
    (15343,4,0),
    (14883,4,0),
    (14408,4,0),
    (13866,4,0),
    (13269,4,0),
    (12552,4,0),
    (11736,4,0),
    (10776,4,0),
    (9591,4,0),
    (8221,4,0),
    (6548,4,0),
    (4922,3,0),
    (2400,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b8n500k36 : Table policyFir7b8n500k36 36 36 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b8n500k36_36⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

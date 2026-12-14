module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 500 through 518 with witness sizes from 35 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b8n500k35 : Mid.Policy := ⟨500, 518, 35, 9, 17961, 83197, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b8n500k35_35 : Covers policyFir7b8n500k35 35 35 := by
  refine ⟨[(74803,1,1),
    (45431,2,998),
    (31405,3,998),
    (24545,4,998),
    (20401,4,998),
    (17587,4,998),
    (15286,5,998),
    (14105,4,0),
    (12756,4,0),
    (11137,4,0),
    (9245,4,0),
    (6818,4,0),
    (4326,3,0),
    (338,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableFir7b8n500k35 : Table policyFir7b8n500k35 35 35 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b8n500k35_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

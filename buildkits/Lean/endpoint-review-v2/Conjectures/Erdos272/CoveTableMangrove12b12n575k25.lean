module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 589 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove12b12n575k25 : Mid.Policy := ⟨575, 589, 25, 13, 13504, 96844, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove12b12n575k25_25 : Covers policyMangrove12b12n575k25 25 25 := by
  refine ⟨[(157070,1,1),
    (104940,2,1),
    (83818,2,998),
    (61094,3,998),
    (47543,4,998),
    (41634,4,998),
    (37247,5,998),
    (34583,5,998),
    (33340,5,998),
    (32019,5,998),
    (29863,4,0),
    (27002,4,0),
    (22271,4,0),
    (14796,4,0),
    (2959,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableMangrove12b12n575k25 : Table policyMangrove12b12n575k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove12b12n575k25_25⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

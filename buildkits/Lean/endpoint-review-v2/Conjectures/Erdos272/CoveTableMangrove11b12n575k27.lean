module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove11b12n575k27 : Mid.Policy := ⟨575, 603, 27, 13, 14066, 95899, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove11b12n575k27_27 : Covers policyMangrove11b12n575k27 27 27 := by
  refine ⟨[(161493,1,1),
    (103744,2,1),
    (69360,3,998),
    (52831,4,998),
    (46173,4,998),
    (41304,5,998),
    (38674,5,998),
    (37548,4,0),
    (36245,4,0),
    (34751,4,0),
    (32153,4,0),
    (29039,4,0),
    (24342,4,0),
    (17437,4,0),
    (9278,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove11b12n575k27 : Table policyMangrove11b12n575k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove11b12n575k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

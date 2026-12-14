module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove12b12n575k26 : Mid.Policy := ⟨575, 603, 26, 13, 13722, 96931, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove12b12n575k26_26 : Covers policyMangrove12b12n575k26 26 26 := by
  refine ⟨[(158722,1,1),
    (104534,2,1),
    (84876,2,998),
    (62323,3,998),
    (49003,4,998),
    (43218,4,998),
    (38640,5,998),
    (36035,5,998),
    (35107,4,0),
    (33918,4,0),
    (32491,4,0),
    (29865,4,0),
    (25651,4,0),
    (19260,4,0),
    (12927,3,0),
    (0,3,0)],?_⟩
  decide +kernel

theorem tableMangrove12b12n575k26 : Table policyMangrove12b12n575k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove12b12n575k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

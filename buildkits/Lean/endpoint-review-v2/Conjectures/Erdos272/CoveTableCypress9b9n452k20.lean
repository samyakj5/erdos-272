module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 452 through 453 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress9b9n452k20 : Mid.Policy := ⟨452, 453, 20, 10, 14787, 95191, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress9b9n452k20_20 : Covers policyCypress9b9n452k20 20 20 := by
  refine ⟨[(90650,1,1),
    (57029,2,998),
    (47555,2,998),
    (37764,3,998),
    (32316,3,998),
    (28644,4,998),
    (25647,4,998),
    (22791,4,998),
    (19789,4,998),
    (17817,4,998),
    (16490,4,998),
    (15613,4,998),
    (13961,4,998),
    (11688,4,998),
    (8683,4,998),
    (2677,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress9b9n452k20 : Table policyCypress9b9n452k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress9b9n452k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

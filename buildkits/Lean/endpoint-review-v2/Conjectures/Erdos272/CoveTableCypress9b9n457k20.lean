module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 457 through 462 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyCypress9b9n457k20 : Mid.Policy := ⟨457, 462, 20, 10, 14662, 94617, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cCypress9b9n457k20_20 : Covers policyCypress9b9n457k20 20 20 := by
  refine ⟨[(89191,1,1),
    (55957,2,998),
    (46714,2,998),
    (37229,3,998),
    (31811,3,998),
    (28090,4,998),
    (24979,4,998),
    (22023,4,998),
    (18972,4,998),
    (16934,4,998),
    (15596,4,998),
    (13633,4,998),
    (11118,4,998),
    (7845,4,998),
    (1038,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableCypress9b9n457k20 : Table policyCypress9b9n457k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cCypress9b9n457k20_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

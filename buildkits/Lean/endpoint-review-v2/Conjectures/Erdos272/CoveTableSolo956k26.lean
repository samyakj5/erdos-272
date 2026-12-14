module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 956 through 999 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo956k26 : Mid.Policy := ⟨956, 999, 8, 5, 8331, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo956k26_26 : Covers policySolo956k26 26 26 := by
  refine ⟨[(179053,1,1),
    (107288,2,1),
    (65685,3,998),
    (43859,4,998),
    (31804,5,998),
    (25079,5,998),
    (18214,5,0),
    (7359,4,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSolo956k26 : Table policySolo956k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo956k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 980 through 999 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo980k27 : Mid.Policy := ⟨980, 999, 8, 5, 8268, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo980k27_27 : Covers policySolo980k27 27 27 := by
  refine ⟨[(173644,1,1),
    (101171,2,1),
    (59784,3,998),
    (38231,4,998),
    (25009,5,998),
    (15864,4,0),
    (5110,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableSolo980k27 : Table policySolo980k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo980k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

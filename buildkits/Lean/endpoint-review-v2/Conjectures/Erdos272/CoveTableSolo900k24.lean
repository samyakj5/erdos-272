module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 900 through 999 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policySolo900k24 : Mid.Policy := ⟨900, 999, 8, 5, 8677, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cSolo900k24_24 : Covers policySolo900k24 24 24 := by
  refine ⟨[(130945,1,1),
    (86975,2,1),
    (64630,2,998),
    (41811,3,998),
    (27166,4,998),
    (18952,4,998),
    (10242,5,998),
    (1192,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableSolo900k24 : Table policySolo900k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cSolo900k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

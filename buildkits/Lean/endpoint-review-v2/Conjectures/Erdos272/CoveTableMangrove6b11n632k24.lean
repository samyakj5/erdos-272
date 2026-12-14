module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 660 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b11n632k24 : Mid.Policy := ⟨632, 660, 24, 12, 11985, 89278, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cMangrove6b11n632k24_24 : Covers policyMangrove6b11n632k24 24 24 := by
  refine ⟨[(106925,1,1),
    (60936,2,998),
    (38412,3,998),
    (25762,4,998),
    (17977,4,998),
    (12294,4,998),
    (3986,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableMangrove6b11n632k24 : Table policyMangrove6b11n632k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b11n632k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

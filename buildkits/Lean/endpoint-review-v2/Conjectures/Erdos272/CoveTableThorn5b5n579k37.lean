module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 579 through 631 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n579k37 : Mid.Policy := ⟨579, 631, 37, 6, 16255, 85532, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n579k37_37 : Covers policyThorn5b5n579k37 37 37 := by
  refine ⟨[(2102,1,2),
    (0,2,9)],?_⟩
  decide +kernel

theorem tableThorn5b5n579k37 : Table policyThorn5b5n579k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n579k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

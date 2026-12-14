module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 35 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyThorn5b5n575k35 : Mid.Policy := ⟨575, 631, 35, 6, 16049, 87960, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cThorn5b5n575k35_35 : Covers policyThorn5b5n575k35 35 35 := by
  refine ⟨[(0,1,2)],?_⟩
  decide +kernel

theorem tableThorn5b5n575k35 : Table policyThorn5b5n575k35 35 35 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cThorn5b5n575k35_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

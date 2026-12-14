module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 519 through 537 with witness sizes from 35 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyFir7b9n519k35 : Mid.Policy := ⟨519, 537, 35, 10, 17330, 85378, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cFir7b9n519k35_35 : Covers policyFir7b9n519k35 35 35 := by
  refine ⟨[(97937,1,1),
    (59364,2,998),
    (43080,3,998),
    (32771,4,998),
    (28391,5,998),
    (26853,5,998),
    (25573,5,998),
    (24811,4,0),
    (23183,4,0),
    (20633,4,0),
    (17848,4,0),
    (14840,4,0),
    (11463,4,0),
    (8793,3,0),
    (4997,3,0),
    (2114,2,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableFir7b9n519k35 : Table policyFir7b9n519k35 35 35 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cFir7b9n519k35_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

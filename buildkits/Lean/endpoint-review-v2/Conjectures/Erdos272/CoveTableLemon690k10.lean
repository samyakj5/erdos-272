module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 10 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLemon690k10 : Mid.Policy := ⟨690, 739, 8, 5, 10037, 88000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLemon690k10_10 : Covers policyLemon690k10 10 11 := by
  refine ⟨[(0,1,1)],?_⟩
  decide +kernel

theorem cLemon690k10_12 : Covers policyLemon690k10 12 12 := by
  refine ⟨[(0,1,1)],?_⟩
  decide +kernel

theorem cLemon690k10_13 : Covers policyLemon690k10 13 14 := by
  refine ⟨[(3305,1,1),
    (0,2,998)],?_⟩
  decide +kernel

theorem cLemon690k10_15 : Covers policyLemon690k10 15 16 := by
  refine ⟨[(27943,1,1),
    (5147,2,998),
    (0,2,998)],?_⟩
  decide +kernel

theorem cLemon690k10_17 : Covers policyLemon690k10 17 17 := by
  refine ⟨[(54030,1,1),
    (24455,2,998),
    (14348,2,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem cLemon690k10_18 : Covers policyLemon690k10 18 19 := by
  refine ⟨[(84465,1,1),
    (48886,2,998),
    (37947,2,998),
    (25094,3,998),
    (17143,3,998),
    (7268,4,998),
    (1538,3,998),
    (0,1,1)],?_⟩
  decide +kernel

theorem cLemon690k10_20 : Covers policyLemon690k10 20 20 := by
  refine ⟨[(116349,1,1),
    (79479,2,1),
    (60858,2,998),
    (43181,3,998),
    (35997,3,998),
    (29005,4,998),
    (23950,4,998),
    (19655,4,998),
    (15618,4,998),
    (12222,4,998),
    (8922,4,998),
    (2475,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tableLemon690k10 : Table policyLemon690k10 10 20 := by
  intro h hh hm
  by_cases h10 : h ≤ 11
  · exact ⟨_,_,by omega,h10,cLemon690k10_10⟩
  by_cases h12 : h ≤ 12
  · exact ⟨_,_,by omega,h12,cLemon690k10_12⟩
  by_cases h13 : h ≤ 14
  · exact ⟨_,_,by omega,h13,cLemon690k10_13⟩
  by_cases h15 : h ≤ 16
  · exact ⟨_,_,by omega,h15,cLemon690k10_15⟩
  by_cases h17 : h ≤ 17
  · exact ⟨_,_,by omega,h17,cLemon690k10_17⟩
  by_cases h18 : h ≤ 19
  · exact ⟨_,_,by omega,h18,cLemon690k10_18⟩
  exact ⟨_,_,by omega,by omega,cLemon690k10_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

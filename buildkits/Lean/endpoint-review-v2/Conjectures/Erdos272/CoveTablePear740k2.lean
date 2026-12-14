module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 740 through 799 with witness sizes from 2 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear740k2 : Mid.Policy := ⟨740, 799, 8, 5, 9404, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear740k2_2 : Covers policyPear740k2 2 12 := by
  refine ⟨[(0,1,1)],?_⟩
  decide +kernel

theorem cPear740k2_13 : Covers policyPear740k2 13 13 := by
  refine ⟨[(285,1,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem cPear740k2_14 : Covers policyPear740k2 14 16 := by
  refine ⟨[(24609,1,1),
    (4269,2,998),
    (0,2,998)],?_⟩
  decide +kernel

theorem cPear740k2_17 : Covers policyPear740k2 17 17 := by
  refine ⟨[(48933,1,1),
    (21171,2,998),
    (10317,2,998),
    (4480,2,998),
    (0,2,998)],?_⟩
  decide +kernel

theorem cPear740k2_18 : Covers policyPear740k2 18 19 := by
  refine ⟨[(77312,1,1),
    (44045,2,998),
    (33681,2,998),
    (21414,3,998),
    (13547,3,998),
    (6396,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem cPear740k2_20 : Covers policyPear740k2 20 20 := by
  refine ⟨[(107042,1,1),
    (64096,2,998),
    (52680,2,998),
    (37343,3,998),
    (31060,3,998),
    (23636,4,998),
    (17676,4,998),
    (12677,4,998),
    (7825,4,998),
    (1740,3,0),
    (0,1,1)],?_⟩
  decide +kernel

theorem tablePear740k2 : Table policyPear740k2 2 20 := by
  intro h hh hm
  by_cases h2 : h ≤ 12
  · exact ⟨_,_,by omega,h2,cPear740k2_2⟩
  by_cases h13 : h ≤ 13
  · exact ⟨_,_,by omega,h13,cPear740k2_13⟩
  by_cases h14 : h ≤ 16
  · exact ⟨_,_,by omega,h14,cPear740k2_14⟩
  by_cases h17 : h ≤ 17
  · exact ⟨_,_,by omega,h17,cPear740k2_17⟩
  by_cases h18 : h ≤ 19
  · exact ⟨_,_,by omega,h18,cPear740k2_18⟩
  exact ⟨_,_,by omega,by omega,cPear740k2_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

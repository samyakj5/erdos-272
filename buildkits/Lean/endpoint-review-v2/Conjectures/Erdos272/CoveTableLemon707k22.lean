module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 707 through 739 with witness sizes from 22 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLemon707k22 : Mid.Policy := ⟨707, 739, 9, 5, 10761, 88000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cLemon707k22_22 : Covers policyLemon707k22 22 23 := by
  refine ⟨[(115678,1,1),
    (73437,2,1),
    (56865,2,998),
    (38750,3,998),
    (26735,4,998),
    (19687,4,998),
    (13925,4,998),
    (7160,5,998),
    (1119,2,0),
    (0,1,1)],?_⟩
  decide +kernel

private theorem partLemon707k22_24_0 : entry policyLemon707k22 24 24 254000 149625 1 1 = true := by decide +kernel

private theorem partLemon707k22_24_1 : entry policyLemon707k22 24 24 149625 97503 2 1 = true := by decide +kernel

private theorem partLemon707k22_24_2 : entry policyLemon707k22 24 24 97503 77670 2 998 = true := by decide +kernel

private theorem partLemon707k22_24_3 : entry policyLemon707k22 24 24 77670 55269 3 998 = true := by decide +kernel

private theorem partLemon707k22_24_4 : entry policyLemon707k22 24 24 55269 41625 4 998 = true := by decide +kernel

private theorem partLemon707k22_24_5 : entry policyLemon707k22 24 24 41625 35382 4 998 = true := by decide +kernel

private theorem partLemon707k22_24_6 : entry policyLemon707k22 24 24 35382 30453 5 998 = true := by decide +kernel

private theorem partLemon707k22_24_7 : entry policyLemon707k22 24 24 30453 26916 5 998 = true := by decide +kernel

private theorem partLemon707k22_24_8 : entry policyLemon707k22 24 24 26916 24543 5 998 = true := by decide +kernel

private theorem partLemon707k22_24_9 : entry policyLemon707k22 24 24 24543 22113 5 998 = true := by decide +kernel

private theorem partLemon707k22_24_10 : entry policyLemon707k22 24 24 22113 19848 4 0 = true := by decide +kernel

private theorem partLemon707k22_24_11 : entry policyLemon707k22 24 24 19848 15392 4 0 = true := by decide +kernel

private theorem partLemon707k22_24_12 : entry policyLemon707k22 24 24 15392 7446 4 0 = true := by decide +kernel

private theorem partLemon707k22_24_13 : entry policyLemon707k22 24 24 7446 0 2 0 = true := by decide +kernel

theorem cLemon707k22_24 : Covers policyLemon707k22 24 24 :=
  ChainAt.cons partLemon707k22_24_0 (ChainAt.cons partLemon707k22_24_1 (ChainAt.cons partLemon707k22_24_2 (ChainAt.cons partLemon707k22_24_3 (ChainAt.cons partLemon707k22_24_4 (ChainAt.cons partLemon707k22_24_5 (ChainAt.cons partLemon707k22_24_6 (ChainAt.cons partLemon707k22_24_7 (ChainAt.cons partLemon707k22_24_8 (ChainAt.cons partLemon707k22_24_9 (ChainAt.cons partLemon707k22_24_10 (ChainAt.cons partLemon707k22_24_11 (ChainAt.cons partLemon707k22_24_12 (ChainAt.endAt partLemon707k22_24_13)))))))))))))

theorem tableLemon707k22 : Table policyLemon707k22 22 24 := by
  intro h hh hm
  by_cases h22 : h ≤ 23
  · exact ⟨_,_,by omega,h22,cLemon707k22_22⟩
  exact ⟨_,_,by omega,by omega,cLemon707k22_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

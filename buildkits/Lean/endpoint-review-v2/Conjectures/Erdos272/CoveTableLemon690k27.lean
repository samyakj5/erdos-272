module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 739 with witness sizes from 27 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyLemon690k27 : Mid.Policy := ⟨690, 739, 2, 1, 11946, 88000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partLemon690k27_27_0 : entry policyLemon690k27 27 27 254000 159827 1 1 = true := by decide +kernel

private theorem partLemon690k27_27_1 : entry policyLemon690k27 27 27 159827 102259 2 1 = true := by decide +kernel

private theorem partLemon690k27_27_2 : entry policyLemon690k27 27 27 102259 65955 3 998 = true := by decide +kernel

private theorem partLemon690k27_27_3 : entry policyLemon690k27 27 27 65955 48815 4 998 = true := by decide +kernel

private theorem partLemon690k27_27_4 : entry policyLemon690k27 27 27 48815 42198 4 998 = true := by decide +kernel

private theorem partLemon690k27_27_5 : entry policyLemon690k27 27 27 42198 36893 5 998 = true := by decide +kernel

private theorem partLemon690k27_27_6 : entry policyLemon690k27 27 27 36893 33553 5 998 = true := by decide +kernel

private theorem partLemon690k27_27_7 : entry policyLemon690k27 27 27 33553 31434 5 998 = true := by decide +kernel

private theorem partLemon690k27_27_8 : entry policyLemon690k27 27 27 31434 30474 5 998 = true := by decide +kernel

private theorem partLemon690k27_27_9 : entry policyLemon690k27 27 27 30474 29021 5 0 = true := by decide +kernel

private theorem partLemon690k27_27_10 : entry policyLemon690k27 27 27 29021 27199 5 0 = true := by decide +kernel

private theorem partLemon690k27_27_11 : entry policyLemon690k27 27 27 27199 24924 4 0 = true := by decide +kernel

private theorem partLemon690k27_27_12 : entry policyLemon690k27 27 27 24924 21065 4 0 = true := by decide +kernel

private theorem partLemon690k27_27_13 : entry policyLemon690k27 27 27 21065 14844 4 0 = true := by decide +kernel

private theorem partLemon690k27_27_14 : entry policyLemon690k27 27 27 14844 8135 3 0 = true := by decide +kernel

private theorem partLemon690k27_27_15 : entry policyLemon690k27 27 27 8135 0 2 0 = true := by decide +kernel

theorem cLemon690k27_27 : Covers policyLemon690k27 27 27 :=
  ChainAt.cons partLemon690k27_27_0 (ChainAt.cons partLemon690k27_27_1 (ChainAt.cons partLemon690k27_27_2 (ChainAt.cons partLemon690k27_27_3 (ChainAt.cons partLemon690k27_27_4 (ChainAt.cons partLemon690k27_27_5 (ChainAt.cons partLemon690k27_27_6 (ChainAt.cons partLemon690k27_27_7 (ChainAt.cons partLemon690k27_27_8 (ChainAt.cons partLemon690k27_27_9 (ChainAt.cons partLemon690k27_27_10 (ChainAt.cons partLemon690k27_27_11 (ChainAt.cons partLemon690k27_27_12 (ChainAt.cons partLemon690k27_27_13 (ChainAt.cons partLemon690k27_27_14 (ChainAt.endAt partLemon690k27_27_15)))))))))))))))

theorem cLemon690k27_28 : Covers policyLemon690k27 28 28 := by
  refine ⟨[(161276,1,1),
    (101320,2,1),
    (65738,3,998),
    (48297,4,998),
    (41580,4,998),
    (36125,5,998),
    (32780,5,998),
    (29784,5,0),
    (26544,4,0),
    (21648,4,0),
    (14257,4,0),
    (5274,3,0),
    (0,2,0)],?_⟩
  decide +kernel

theorem tableLemon690k27 : Table policyLemon690k27 27 28 := by
  intro h hh hm
  by_cases h27 : h ≤ 27
  · exact ⟨_,_,by omega,h27,cLemon690k27_27⟩
  exact ⟨_,_,by omega,by omega,cLemon690k27_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

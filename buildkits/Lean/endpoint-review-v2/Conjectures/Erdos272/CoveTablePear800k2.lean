module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 2 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear800k2 : Mid.Policy := ⟨800, 849, 3, 2, 8647, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear800k2_2 : Covers policyPear800k2 2 13 := by
  refine ⟨[(0,1,1)],?_⟩
  decide +kernel

theorem cPear800k2_14 : Covers policyPear800k2 14 15 := by
  refine ⟨[(15250,1,1),
    (0,2,998)],?_⟩
  decide +kernel

theorem cPear800k2_16 : Covers policyPear800k2 16 16 := by
  refine ⟨[(37750,1,1),
    (11340,2,998),
    (0,2,998)],?_⟩
  decide +kernel

theorem cPear800k2_17 : Covers policyPear800k2 17 18 := by
  refine ⟨[(64000,1,1),
    (32591,2,998),
    (22977,2,998),
    (8511,3,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem cPear800k2_19 : Covers policyPear800k2 19 19 := by
  refine ⟨[(91500,1,1),
    (51171,2,998),
    (39944,2,998),
    (24686,3,998),
    (17137,3,998),
    (6233,4,998),
    (0,3,0)],?_⟩
  decide +kernel

private theorem partPear800k2_20_0 : entry policyPear800k2 20 20 254000 121500 1 1 = true := by decide +kernel

private theorem partPear800k2_20_1 : entry policyPear800k2 20 20 121500 83678 2 1 = true := by decide +kernel

private theorem partPear800k2_20_2 : entry policyPear800k2 20 20 83678 63328 2 998 = true := by decide +kernel

private theorem partPear800k2_20_3 : entry policyPear800k2 20 20 63328 44027 3 998 = true := by decide +kernel

private theorem partPear800k2_20_4 : entry policyPear800k2 20 20 44027 36215 3 998 = true := by decide +kernel

private theorem partPear800k2_20_5 : entry policyPear800k2 20 20 36215 28066 4 998 = true := by decide +kernel

private theorem partPear800k2_20_6 : entry policyPear800k2 20 20 28066 22809 4 998 = true := by decide +kernel

private theorem partPear800k2_20_7 : entry policyPear800k2 20 20 22809 18757 4 998 = true := by decide +kernel

private theorem partPear800k2_20_8 : entry policyPear800k2 20 20 18757 15078 4 998 = true := by decide +kernel

private theorem partPear800k2_20_9 : entry policyPear800k2 20 20 15078 10244 5 998 = true := by decide +kernel

private theorem partPear800k2_20_10 : entry policyPear800k2 20 20 10244 4488 5 998 = true := by decide +kernel

private theorem partPear800k2_20_11 : entry policyPear800k2 20 20 4488 0 2 0 = true := by decide +kernel

theorem cPear800k2_20 : Covers policyPear800k2 20 20 :=
  ChainAt.cons partPear800k2_20_0 (ChainAt.cons partPear800k2_20_1 (ChainAt.cons partPear800k2_20_2 (ChainAt.cons partPear800k2_20_3 (ChainAt.cons partPear800k2_20_4 (ChainAt.cons partPear800k2_20_5 (ChainAt.cons partPear800k2_20_6 (ChainAt.cons partPear800k2_20_7 (ChainAt.cons partPear800k2_20_8 (ChainAt.cons partPear800k2_20_9 (ChainAt.cons partPear800k2_20_10 (ChainAt.endAt partPear800k2_20_11)))))))))))

theorem tablePear800k2 : Table policyPear800k2 2 20 := by
  intro h hh hm
  by_cases h2 : h ≤ 13
  · exact ⟨_,_,by omega,h2,cPear800k2_2⟩
  by_cases h14 : h ≤ 15
  · exact ⟨_,_,by omega,h14,cPear800k2_14⟩
  by_cases h16 : h ≤ 16
  · exact ⟨_,_,by omega,h16,cPear800k2_16⟩
  by_cases h17 : h ≤ 18
  · exact ⟨_,_,by omega,h17,cPear800k2_17⟩
  by_cases h19 : h ≤ 19
  · exact ⟨_,_,by omega,h19,cPear800k2_19⟩
  exact ⟨_,_,by omega,by omega,cPear800k2_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 850 through 899 with witness sizes from 2 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear850k2 : Mid.Policy := ⟨850, 899, 7, 5, 8130, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem cPear850k2_2 : Covers policyPear850k2 2 12 := by
  refine ⟨[(0,1,1)],?_⟩
  decide +kernel

theorem cPear850k2_13 : Covers policyPear850k2 13 14 := by
  refine ⟨[(8266,1,1),
    (0,2,998)],?_⟩
  decide +kernel

theorem cPear850k2_15 : Covers policyPear850k2 15 16 := by
  refine ⟨[(52972,1,1),
    (25110,2,998),
    (14581,2,998),
    (0,3,998)],?_⟩
  decide +kernel

theorem cPear850k2_17 : Covers policyPear850k2 17 18 := by
  refine ⟨[(80030,1,1),
    (44440,2,998),
    (33499,2,998),
    (19590,3,998),
    (9971,3,998),
    (1669,3,998),
    (715,1,1),
    (0,1,1)],?_⟩
  decide +kernel

theorem cPear850k2_19 : Covers policyPear850k2 19 19 := by
  refine ⟨[(108265,1,1),
    (63110,2,998),
    (50727,2,998),
    (33711,3,998),
    (26082,3,998),
    (17213,4,998),
    (9598,4,998),
    (1595,4,998),
    (0,1,1)],?_⟩
  decide +kernel

private theorem partPear850k2_20_0 : entry policyPear850k2 20 20 254000 138854 1 1 = true := by decide +kernel

private theorem partPear850k2_20_1 : entry policyPear850k2 20 20 138854 97649 2 1 = true := by decide +kernel

private theorem partPear850k2_20_2 : entry policyPear850k2 20 20 97649 74027 2 998 = true := by decide +kernel

private theorem partPear850k2_20_3 : entry policyPear850k2 20 20 74027 52128 3 998 = true := by decide +kernel

private theorem partPear850k2_20_4 : entry policyPear850k2 20 20 52128 43512 3 998 = true := by decide +kernel

private theorem partPear850k2_20_5 : entry policyPear850k2 20 20 43512 34572 4 998 = true := by decide +kernel

private theorem partPear850k2_20_6 : entry policyPear850k2 20 20 34572 29528 4 998 = true := by decide +kernel

private theorem partPear850k2_20_7 : entry policyPear850k2 20 20 29528 26344 4 998 = true := by decide +kernel

private theorem partPear850k2_20_8 : entry policyPear850k2 20 20 26344 24286 4 998 = true := by decide +kernel

private theorem partPear850k2_20_9 : entry policyPear850k2 20 20 24286 21406 5 998 = true := by decide +kernel

private theorem partPear850k2_20_10 : entry policyPear850k2 20 20 21406 18970 5 998 = true := by decide +kernel

private theorem partPear850k2_20_11 : entry policyPear850k2 20 20 18970 16300 5 998 = true := by decide +kernel

private theorem partPear850k2_20_12 : entry policyPear850k2 20 20 16300 13356 5 998 = true := by decide +kernel

private theorem partPear850k2_20_13 : entry policyPear850k2 20 20 13356 9985 5 998 = true := by decide +kernel

private theorem partPear850k2_20_14 : entry policyPear850k2 20 20 9985 4830 4 0 = true := by decide +kernel

private theorem partPear850k2_20_15 : entry policyPear850k2 20 20 4830 0 2 0 = true := by decide +kernel

theorem cPear850k2_20 : Covers policyPear850k2 20 20 :=
  ChainAt.cons partPear850k2_20_0 (ChainAt.cons partPear850k2_20_1 (ChainAt.cons partPear850k2_20_2 (ChainAt.cons partPear850k2_20_3 (ChainAt.cons partPear850k2_20_4 (ChainAt.cons partPear850k2_20_5 (ChainAt.cons partPear850k2_20_6 (ChainAt.cons partPear850k2_20_7 (ChainAt.cons partPear850k2_20_8 (ChainAt.cons partPear850k2_20_9 (ChainAt.cons partPear850k2_20_10 (ChainAt.cons partPear850k2_20_11 (ChainAt.cons partPear850k2_20_12 (ChainAt.cons partPear850k2_20_13 (ChainAt.cons partPear850k2_20_14 (ChainAt.endAt partPear850k2_20_15)))))))))))))))

theorem tablePear850k2 : Table policyPear850k2 2 20 := by
  intro h hh hm
  by_cases h2 : h ≤ 12
  · exact ⟨_,_,by omega,h2,cPear850k2_2⟩
  by_cases h13 : h ≤ 14
  · exact ⟨_,_,by omega,h13,cPear850k2_13⟩
  by_cases h15 : h ≤ 16
  · exact ⟨_,_,by omega,h15,cPear850k2_15⟩
  by_cases h17 : h ≤ 18
  · exact ⟨_,_,by omega,h17,cPear850k2_17⟩
  by_cases h19 : h ≤ 19
  · exact ⟨_,_,by omega,h19,cPear850k2_19⟩
  exact ⟨_,_,by omega,by omega,cPear850k2_20⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

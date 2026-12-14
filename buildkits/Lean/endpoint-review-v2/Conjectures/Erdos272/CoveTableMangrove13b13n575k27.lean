module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove13b13n575k27 : Mid.Policy := ⟨575, 603, 27, 14, 14066, 98094, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove13b13n575k27_27_0 : entry policyMangrove13b13n575k27 27 27 254000 199298 1 1 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_1 : entry policyMangrove13b13n575k27 27 27 199298 126201 2 1 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_2 : entry policyMangrove13b13n575k27 27 27 126201 104468 3 1 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_3 : entry policyMangrove13b13n575k27 27 27 104468 81376 3 998 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_4 : entry policyMangrove13b13n575k27 27 27 81376 65743 4 998 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_5 : entry policyMangrove13b13n575k27 27 27 65743 60237 4 998 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_6 : entry policyMangrove13b13n575k27 27 27 60237 55937 5 998 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_7 : entry policyMangrove13b13n575k27 27 27 55937 53736 5 998 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_8 : entry policyMangrove13b13n575k27 27 27 53736 52874 5 998 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_9 : entry policyMangrove13b13n575k27 27 27 52874 52022 5 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_10 : entry policyMangrove13b13n575k27 27 27 52022 51215 5 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_11 : entry policyMangrove13b13n575k27 27 27 51215 50171 5 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_12 : entry policyMangrove13b13n575k27 27 27 50171 48656 5 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_13 : entry policyMangrove13b13n575k27 27 27 48656 47103 5 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_14 : entry policyMangrove13b13n575k27 27 27 47103 44909 5 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_15 : entry policyMangrove13b13n575k27 27 27 44909 43138 4 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_16 : entry policyMangrove13b13n575k27 27 27 43138 41145 4 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_17 : entry policyMangrove13b13n575k27 27 27 41145 38156 4 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_18 : entry policyMangrove13b13n575k27 27 27 38156 34756 4 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_19 : entry policyMangrove13b13n575k27 27 27 34756 29962 4 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_20 : entry policyMangrove13b13n575k27 27 27 29962 23296 4 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_21 : entry policyMangrove13b13n575k27 27 27 23296 13887 4 0 = true := by decide +kernel

private theorem partMangrove13b13n575k27_27_22 : entry policyMangrove13b13n575k27 27 27 13887 0 3 0 = true := by decide +kernel

theorem cMangrove13b13n575k27_27 : Covers policyMangrove13b13n575k27 27 27 :=
  ChainAt.cons partMangrove13b13n575k27_27_0 (ChainAt.cons partMangrove13b13n575k27_27_1 (ChainAt.cons partMangrove13b13n575k27_27_2 (ChainAt.cons partMangrove13b13n575k27_27_3 (ChainAt.cons partMangrove13b13n575k27_27_4 (ChainAt.cons partMangrove13b13n575k27_27_5 (ChainAt.cons partMangrove13b13n575k27_27_6 (ChainAt.cons partMangrove13b13n575k27_27_7 (ChainAt.cons partMangrove13b13n575k27_27_8 (ChainAt.cons partMangrove13b13n575k27_27_9 (ChainAt.cons partMangrove13b13n575k27_27_10 (ChainAt.cons partMangrove13b13n575k27_27_11 (ChainAt.cons partMangrove13b13n575k27_27_12 (ChainAt.cons partMangrove13b13n575k27_27_13 (ChainAt.cons partMangrove13b13n575k27_27_14 (ChainAt.cons partMangrove13b13n575k27_27_15 (ChainAt.cons partMangrove13b13n575k27_27_16 (ChainAt.cons partMangrove13b13n575k27_27_17 (ChainAt.cons partMangrove13b13n575k27_27_18 (ChainAt.cons partMangrove13b13n575k27_27_19 (ChainAt.cons partMangrove13b13n575k27_27_20 (ChainAt.cons partMangrove13b13n575k27_27_21 (ChainAt.endAt partMangrove13b13n575k27_27_22))))))))))))))))))))))

theorem tableMangrove13b13n575k27 : Table policyMangrove13b13n575k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove13b13n575k27_27⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

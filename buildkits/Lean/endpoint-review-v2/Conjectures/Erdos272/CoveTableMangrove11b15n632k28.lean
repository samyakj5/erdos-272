module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove11b15n632k28 : Mid.Policy := ⟨632, 689, 28, 16, 13089, 95442, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove11b15n632k28_28_0 : entry policyMangrove11b15n632k28 28 28 254000 153224 2 1 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_1 : entry policyMangrove11b15n632k28 28 28 153224 122972 3 1 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_2 : entry policyMangrove11b15n632k28 28 28 122972 103071 4 1 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_3 : entry policyMangrove11b15n632k28 28 28 103071 87150 4 998 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_4 : entry policyMangrove11b15n632k28 28 28 87150 78116 5 998 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_5 : entry policyMangrove11b15n632k28 28 28 78116 74652 5 998 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_6 : entry policyMangrove11b15n632k28 28 28 74652 73121 5 998 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_7 : entry policyMangrove11b15n632k28 28 28 73121 71883 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_8 : entry policyMangrove11b15n632k28 28 28 71883 70647 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_9 : entry policyMangrove11b15n632k28 28 28 70647 69577 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_10 : entry policyMangrove11b15n632k28 28 28 69577 68319 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_11 : entry policyMangrove11b15n632k28 28 28 68319 67027 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_12 : entry policyMangrove11b15n632k28 28 28 67027 65807 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_13 : entry policyMangrove11b15n632k28 28 28 65807 64638 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_14 : entry policyMangrove11b15n632k28 28 28 64638 63532 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_15 : entry policyMangrove11b15n632k28 28 28 63532 62283 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_16 : entry policyMangrove11b15n632k28 28 28 62283 60902 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_17 : entry policyMangrove11b15n632k28 28 28 60902 59640 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_18 : entry policyMangrove11b15n632k28 28 28 59640 58381 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_19 : entry policyMangrove11b15n632k28 28 28 58381 57134 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_20 : entry policyMangrove11b15n632k28 28 28 57134 55291 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_21 : entry policyMangrove11b15n632k28 28 28 55291 53452 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_22 : entry policyMangrove11b15n632k28 28 28 53452 51657 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_23 : entry policyMangrove11b15n632k28 28 28 51657 49329 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_24 : entry policyMangrove11b15n632k28 28 28 49329 47002 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_25 : entry policyMangrove11b15n632k28 28 28 47002 44447 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_26 : entry policyMangrove11b15n632k28 28 28 44447 41244 5 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_27 : entry policyMangrove11b15n632k28 28 28 41244 38282 4 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_28 : entry policyMangrove11b15n632k28 28 28 38282 34190 4 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_29 : entry policyMangrove11b15n632k28 28 28 34190 29353 4 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_30 : entry policyMangrove11b15n632k28 28 28 29353 21917 4 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_31 : entry policyMangrove11b15n632k28 28 28 21917 11320 4 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_32 : entry policyMangrove11b15n632k28 28 28 11320 3055 2 0 = true := by decide +kernel

private theorem partMangrove11b15n632k28_28_33 : entry policyMangrove11b15n632k28 28 28 3055 0 1 1 = true := by decide +kernel

theorem cMangrove11b15n632k28_28 : Covers policyMangrove11b15n632k28 28 28 :=
  ChainAt.cons partMangrove11b15n632k28_28_0 (ChainAt.cons partMangrove11b15n632k28_28_1 (ChainAt.cons partMangrove11b15n632k28_28_2 (ChainAt.cons partMangrove11b15n632k28_28_3 (ChainAt.cons partMangrove11b15n632k28_28_4 (ChainAt.cons partMangrove11b15n632k28_28_5 (ChainAt.cons partMangrove11b15n632k28_28_6 (ChainAt.cons partMangrove11b15n632k28_28_7 (ChainAt.cons partMangrove11b15n632k28_28_8 (ChainAt.cons partMangrove11b15n632k28_28_9 (ChainAt.cons partMangrove11b15n632k28_28_10 (ChainAt.cons partMangrove11b15n632k28_28_11 (ChainAt.cons partMangrove11b15n632k28_28_12 (ChainAt.cons partMangrove11b15n632k28_28_13 (ChainAt.cons partMangrove11b15n632k28_28_14 (ChainAt.cons partMangrove11b15n632k28_28_15 (ChainAt.cons partMangrove11b15n632k28_28_16 (ChainAt.cons partMangrove11b15n632k28_28_17 (ChainAt.cons partMangrove11b15n632k28_28_18 (ChainAt.cons partMangrove11b15n632k28_28_19 (ChainAt.cons partMangrove11b15n632k28_28_20 (ChainAt.cons partMangrove11b15n632k28_28_21 (ChainAt.cons partMangrove11b15n632k28_28_22 (ChainAt.cons partMangrove11b15n632k28_28_23 (ChainAt.cons partMangrove11b15n632k28_28_24 (ChainAt.cons partMangrove11b15n632k28_28_25 (ChainAt.cons partMangrove11b15n632k28_28_26 (ChainAt.cons partMangrove11b15n632k28_28_27 (ChainAt.cons partMangrove11b15n632k28_28_28 (ChainAt.cons partMangrove11b15n632k28_28_29 (ChainAt.cons partMangrove11b15n632k28_28_30 (ChainAt.cons partMangrove11b15n632k28_28_31 (ChainAt.cons partMangrove11b15n632k28_28_32 (ChainAt.endAt partMangrove11b15n632k28_28_33)))))))))))))))))))))))))))))))))

theorem tableMangrove11b15n632k28 : Table policyMangrove11b15n632k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove11b15n632k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

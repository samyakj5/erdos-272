module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 603 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove11b13n575k28 : Mid.Policy := ⟨575, 603, 28, 14, 14158, 95992, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove11b13n575k28_28_0 : entry policyMangrove11b13n575k28 28 28 254000 203139 1 1 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_1 : entry policyMangrove11b13n575k28 28 28 203139 129038 2 1 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_2 : entry policyMangrove11b13n575k28 28 28 129038 106522 3 1 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_3 : entry policyMangrove11b13n575k28 28 28 106522 84028 3 998 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_4 : entry policyMangrove11b13n575k28 28 28 84028 68711 4 998 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_5 : entry policyMangrove11b13n575k28 28 28 68711 63559 4 998 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_6 : entry policyMangrove11b13n575k28 28 28 63559 59346 5 998 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_7 : entry policyMangrove11b13n575k28 28 28 59346 57876 5 998 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_8 : entry policyMangrove11b13n575k28 28 28 57876 56451 5 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_9 : entry policyMangrove11b13n575k28 28 28 56451 55153 5 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_10 : entry policyMangrove11b13n575k28 28 28 55153 53927 5 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_11 : entry policyMangrove11b13n575k28 28 28 53927 52619 5 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_12 : entry policyMangrove11b13n575k28 28 28 52619 50844 5 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_13 : entry policyMangrove11b13n575k28 28 28 50844 49121 5 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_14 : entry policyMangrove11b13n575k28 28 28 49121 46863 5 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_15 : entry policyMangrove11b13n575k28 28 28 46863 44642 5 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_16 : entry policyMangrove11b13n575k28 28 28 44642 42278 4 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_17 : entry policyMangrove11b13n575k28 28 28 42278 39703 4 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_18 : entry policyMangrove11b13n575k28 28 28 39703 36860 4 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_19 : entry policyMangrove11b13n575k28 28 28 36860 33779 4 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_20 : entry policyMangrove11b13n575k28 28 28 33779 29429 4 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_21 : entry policyMangrove11b13n575k28 28 28 29429 22713 4 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_22 : entry policyMangrove11b13n575k28 28 28 22713 14266 4 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_23 : entry policyMangrove11b13n575k28 28 28 14266 2118 3 0 = true := by decide +kernel

private theorem partMangrove11b13n575k28_28_24 : entry policyMangrove11b13n575k28 28 28 2118 0 1 1 = true := by decide +kernel

theorem cMangrove11b13n575k28_28 : Covers policyMangrove11b13n575k28 28 28 :=
  ChainAt.cons partMangrove11b13n575k28_28_0 (ChainAt.cons partMangrove11b13n575k28_28_1 (ChainAt.cons partMangrove11b13n575k28_28_2 (ChainAt.cons partMangrove11b13n575k28_28_3 (ChainAt.cons partMangrove11b13n575k28_28_4 (ChainAt.cons partMangrove11b13n575k28_28_5 (ChainAt.cons partMangrove11b13n575k28_28_6 (ChainAt.cons partMangrove11b13n575k28_28_7 (ChainAt.cons partMangrove11b13n575k28_28_8 (ChainAt.cons partMangrove11b13n575k28_28_9 (ChainAt.cons partMangrove11b13n575k28_28_10 (ChainAt.cons partMangrove11b13n575k28_28_11 (ChainAt.cons partMangrove11b13n575k28_28_12 (ChainAt.cons partMangrove11b13n575k28_28_13 (ChainAt.cons partMangrove11b13n575k28_28_14 (ChainAt.cons partMangrove11b13n575k28_28_15 (ChainAt.cons partMangrove11b13n575k28_28_16 (ChainAt.cons partMangrove11b13n575k28_28_17 (ChainAt.cons partMangrove11b13n575k28_28_18 (ChainAt.cons partMangrove11b13n575k28_28_19 (ChainAt.cons partMangrove11b13n575k28_28_20 (ChainAt.cons partMangrove11b13n575k28_28_21 (ChainAt.cons partMangrove11b13n575k28_28_22 (ChainAt.cons partMangrove11b13n575k28_28_23 (ChainAt.endAt partMangrove11b13n575k28_28_24))))))))))))))))))))))))

theorem tableMangrove11b13n575k28 : Table policyMangrove11b13n575k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove11b13n575k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

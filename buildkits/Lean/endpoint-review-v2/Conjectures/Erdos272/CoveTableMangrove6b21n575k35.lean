module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 35 to 35. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b21n575k35 : Mid.Policy := ⟨575, 631, 35, 22, 16049, 89451, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove6b21n575k35_35_0 : entry policyMangrove6b21n575k35 35 35 254000 173967 3 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_1 : entry policyMangrove6b21n575k35 35 35 173967 148207 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_2 : entry policyMangrove6b21n575k35 35 35 148207 134399 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_3 : entry policyMangrove6b21n575k35 35 35 134399 122772 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_4 : entry policyMangrove6b21n575k35 35 35 122772 112330 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_5 : entry policyMangrove6b21n575k35 35 35 112330 101589 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_6 : entry policyMangrove6b21n575k35 35 35 101589 91214 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_7 : entry policyMangrove6b21n575k35 35 35 91214 83158 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_8 : entry policyMangrove6b21n575k35 35 35 83158 74390 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_9 : entry policyMangrove6b21n575k35 35 35 74390 67610 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_10 : entry policyMangrove6b21n575k35 35 35 67610 62199 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_11 : entry policyMangrove6b21n575k35 35 35 62199 58019 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_12 : entry policyMangrove6b21n575k35 35 35 58019 54432 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_13 : entry policyMangrove6b21n575k35 35 35 54432 51173 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_14 : entry policyMangrove6b21n575k35 35 35 51173 47997 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_15 : entry policyMangrove6b21n575k35 35 35 47997 45499 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_16 : entry policyMangrove6b21n575k35 35 35 45499 43552 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_17 : entry policyMangrove6b21n575k35 35 35 43552 41324 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_18 : entry policyMangrove6b21n575k35 35 35 41324 38852 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_19 : entry policyMangrove6b21n575k35 35 35 38852 36650 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_20 : entry policyMangrove6b21n575k35 35 35 36650 34614 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_21 : entry policyMangrove6b21n575k35 35 35 34614 31828 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_22 : entry policyMangrove6b21n575k35 35 35 31828 29331 5 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_23 : entry policyMangrove6b21n575k35 35 35 29331 27654 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_24 : entry policyMangrove6b21n575k35 35 35 27654 25957 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_25 : entry policyMangrove6b21n575k35 35 35 25957 24285 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_26 : entry policyMangrove6b21n575k35 35 35 24285 22635 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_27 : entry policyMangrove6b21n575k35 35 35 22635 20125 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_28 : entry policyMangrove6b21n575k35 35 35 20125 15729 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_29 : entry policyMangrove6b21n575k35 35 35 15729 10512 4 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_30 : entry policyMangrove6b21n575k35 35 35 10512 5285 3 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_31 : entry policyMangrove6b21n575k35 35 35 5285 264 2 0 = true := by decide +kernel

private theorem partMangrove6b21n575k35_35_32 : entry policyMangrove6b21n575k35 35 35 264 0 1 1 = true := by decide +kernel

theorem cMangrove6b21n575k35_35 : Covers policyMangrove6b21n575k35 35 35 :=
  ChainAt.cons partMangrove6b21n575k35_35_0 (ChainAt.cons partMangrove6b21n575k35_35_1 (ChainAt.cons partMangrove6b21n575k35_35_2 (ChainAt.cons partMangrove6b21n575k35_35_3 (ChainAt.cons partMangrove6b21n575k35_35_4 (ChainAt.cons partMangrove6b21n575k35_35_5 (ChainAt.cons partMangrove6b21n575k35_35_6 (ChainAt.cons partMangrove6b21n575k35_35_7 (ChainAt.cons partMangrove6b21n575k35_35_8 (ChainAt.cons partMangrove6b21n575k35_35_9 (ChainAt.cons partMangrove6b21n575k35_35_10 (ChainAt.cons partMangrove6b21n575k35_35_11 (ChainAt.cons partMangrove6b21n575k35_35_12 (ChainAt.cons partMangrove6b21n575k35_35_13 (ChainAt.cons partMangrove6b21n575k35_35_14 (ChainAt.cons partMangrove6b21n575k35_35_15 (ChainAt.cons partMangrove6b21n575k35_35_16 (ChainAt.cons partMangrove6b21n575k35_35_17 (ChainAt.cons partMangrove6b21n575k35_35_18 (ChainAt.cons partMangrove6b21n575k35_35_19 (ChainAt.cons partMangrove6b21n575k35_35_20 (ChainAt.cons partMangrove6b21n575k35_35_21 (ChainAt.cons partMangrove6b21n575k35_35_22 (ChainAt.cons partMangrove6b21n575k35_35_23 (ChainAt.cons partMangrove6b21n575k35_35_24 (ChainAt.cons partMangrove6b21n575k35_35_25 (ChainAt.cons partMangrove6b21n575k35_35_26 (ChainAt.cons partMangrove6b21n575k35_35_27 (ChainAt.cons partMangrove6b21n575k35_35_28 (ChainAt.cons partMangrove6b21n575k35_35_29 (ChainAt.cons partMangrove6b21n575k35_35_30 (ChainAt.cons partMangrove6b21n575k35_35_31 (ChainAt.endAt partMangrove6b21n575k35_35_32))))))))))))))))))))))))))))))))

theorem tableMangrove6b21n575k35 : Table policyMangrove6b21n575k35 35 35 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b21n575k35_35⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

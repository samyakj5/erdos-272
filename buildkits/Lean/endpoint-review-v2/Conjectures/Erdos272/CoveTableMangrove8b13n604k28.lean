module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 28 to 28. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove8b13n604k28 : Mid.Policy := ⟨604, 631, 28, 14, 13499, 92506, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove8b13n604k28_28_0 : entry policyMangrove8b13n604k28 28 28 254000 192263 1 1 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_1 : entry policyMangrove8b13n604k28 28 28 192263 121354 2 1 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_2 : entry policyMangrove8b13n604k28 28 28 121354 91380 3 1 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_3 : entry policyMangrove8b13n604k28 28 28 91380 68048 4 998 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_4 : entry policyMangrove8b13n604k28 28 28 68048 60170 4 998 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_5 : entry policyMangrove8b13n604k28 28 28 60170 55012 5 998 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_6 : entry policyMangrove8b13n604k28 28 28 55012 52592 5 998 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_7 : entry policyMangrove8b13n604k28 28 28 52592 51663 5 998 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_8 : entry policyMangrove8b13n604k28 28 28 51663 51171 5 998 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_9 : entry policyMangrove8b13n604k28 28 28 51171 50878 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_10 : entry policyMangrove8b13n604k28 28 28 50878 50101 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_11 : entry policyMangrove8b13n604k28 28 28 50101 49373 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_12 : entry policyMangrove8b13n604k28 28 28 49373 48616 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_13 : entry policyMangrove8b13n604k28 28 28 48616 47914 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_14 : entry policyMangrove8b13n604k28 28 28 47914 47213 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_15 : entry policyMangrove8b13n604k28 28 28 47213 45937 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_16 : entry policyMangrove8b13n604k28 28 28 45937 44718 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_17 : entry policyMangrove8b13n604k28 28 28 44718 43462 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_18 : entry policyMangrove8b13n604k28 28 28 43462 42179 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_19 : entry policyMangrove8b13n604k28 28 28 42179 40329 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_20 : entry policyMangrove8b13n604k28 28 28 40329 38872 4 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_21 : entry policyMangrove8b13n604k28 28 28 38872 37229 4 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_22 : entry policyMangrove8b13n604k28 28 28 37229 34600 5 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_23 : entry policyMangrove8b13n604k28 28 28 34600 31668 4 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_24 : entry policyMangrove8b13n604k28 28 28 31668 27415 4 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_25 : entry policyMangrove8b13n604k28 28 28 27415 21502 4 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_26 : entry policyMangrove8b13n604k28 28 28 21502 13837 4 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_27 : entry policyMangrove8b13n604k28 28 28 13837 2858 3 0 = true := by decide +kernel

private theorem partMangrove8b13n604k28_28_28 : entry policyMangrove8b13n604k28 28 28 2858 0 1 1 = true := by decide +kernel

theorem cMangrove8b13n604k28_28 : Covers policyMangrove8b13n604k28 28 28 :=
  ChainAt.cons partMangrove8b13n604k28_28_0 (ChainAt.cons partMangrove8b13n604k28_28_1 (ChainAt.cons partMangrove8b13n604k28_28_2 (ChainAt.cons partMangrove8b13n604k28_28_3 (ChainAt.cons partMangrove8b13n604k28_28_4 (ChainAt.cons partMangrove8b13n604k28_28_5 (ChainAt.cons partMangrove8b13n604k28_28_6 (ChainAt.cons partMangrove8b13n604k28_28_7 (ChainAt.cons partMangrove8b13n604k28_28_8 (ChainAt.cons partMangrove8b13n604k28_28_9 (ChainAt.cons partMangrove8b13n604k28_28_10 (ChainAt.cons partMangrove8b13n604k28_28_11 (ChainAt.cons partMangrove8b13n604k28_28_12 (ChainAt.cons partMangrove8b13n604k28_28_13 (ChainAt.cons partMangrove8b13n604k28_28_14 (ChainAt.cons partMangrove8b13n604k28_28_15 (ChainAt.cons partMangrove8b13n604k28_28_16 (ChainAt.cons partMangrove8b13n604k28_28_17 (ChainAt.cons partMangrove8b13n604k28_28_18 (ChainAt.cons partMangrove8b13n604k28_28_19 (ChainAt.cons partMangrove8b13n604k28_28_20 (ChainAt.cons partMangrove8b13n604k28_28_21 (ChainAt.cons partMangrove8b13n604k28_28_22 (ChainAt.cons partMangrove8b13n604k28_28_23 (ChainAt.cons partMangrove8b13n604k28_28_24 (ChainAt.cons partMangrove8b13n604k28_28_25 (ChainAt.cons partMangrove8b13n604k28_28_26 (ChainAt.cons partMangrove8b13n604k28_28_27 (ChainAt.endAt partMangrove8b13n604k28_28_28))))))))))))))))))))))))))))

theorem tableMangrove8b13n604k28 : Table policyMangrove8b13n604k28 28 28 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove8b13n604k28_28⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

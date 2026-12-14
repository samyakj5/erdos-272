module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 31 to 31. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove9b19n632k31 : Mid.Policy := ⟨632, 689, 31, 20, 13845, 93475, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove9b19n632k31_31_0 : entry policyMangrove9b19n632k31 31 31 254000 192422 3 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_1 : entry policyMangrove9b19n632k31 31 31 192422 162086 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_2 : entry policyMangrove9b19n632k31 31 31 162086 146745 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_3 : entry policyMangrove9b19n632k31 31 31 146745 137901 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_4 : entry policyMangrove9b19n632k31 31 31 137901 132619 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_5 : entry policyMangrove9b19n632k31 31 31 132619 129439 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_6 : entry policyMangrove9b19n632k31 31 31 129439 127497 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_7 : entry policyMangrove9b19n632k31 31 31 127497 126140 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_8 : entry policyMangrove9b19n632k31 31 31 126140 125348 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_9 : entry policyMangrove9b19n632k31 31 31 125348 124905 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_10 : entry policyMangrove9b19n632k31 31 31 124905 117419 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_11 : entry policyMangrove9b19n632k31 31 31 117419 108329 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_12 : entry policyMangrove9b19n632k31 31 31 108329 95799 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_13 : entry policyMangrove9b19n632k31 31 31 95799 85169 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_14 : entry policyMangrove9b19n632k31 31 31 85169 76014 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_15 : entry policyMangrove9b19n632k31 31 31 76014 68227 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_16 : entry policyMangrove9b19n632k31 31 31 68227 61387 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_17 : entry policyMangrove9b19n632k31 31 31 61387 55015 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_18 : entry policyMangrove9b19n632k31 31 31 55015 50461 4 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_19 : entry policyMangrove9b19n632k31 31 31 50461 44263 5 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_20 : entry policyMangrove9b19n632k31 31 31 44263 38477 4 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_21 : entry policyMangrove9b19n632k31 31 31 38477 32552 4 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_22 : entry policyMangrove9b19n632k31 31 31 32552 24844 4 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_23 : entry policyMangrove9b19n632k31 31 31 24844 15264 4 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_24 : entry policyMangrove9b19n632k31 31 31 15264 3496 3 0 = true := by decide +kernel

private theorem partMangrove9b19n632k31_31_25 : entry policyMangrove9b19n632k31 31 31 3496 0 1 1 = true := by decide +kernel

theorem cMangrove9b19n632k31_31 : Covers policyMangrove9b19n632k31 31 31 :=
  ChainAt.cons partMangrove9b19n632k31_31_0 (ChainAt.cons partMangrove9b19n632k31_31_1 (ChainAt.cons partMangrove9b19n632k31_31_2 (ChainAt.cons partMangrove9b19n632k31_31_3 (ChainAt.cons partMangrove9b19n632k31_31_4 (ChainAt.cons partMangrove9b19n632k31_31_5 (ChainAt.cons partMangrove9b19n632k31_31_6 (ChainAt.cons partMangrove9b19n632k31_31_7 (ChainAt.cons partMangrove9b19n632k31_31_8 (ChainAt.cons partMangrove9b19n632k31_31_9 (ChainAt.cons partMangrove9b19n632k31_31_10 (ChainAt.cons partMangrove9b19n632k31_31_11 (ChainAt.cons partMangrove9b19n632k31_31_12 (ChainAt.cons partMangrove9b19n632k31_31_13 (ChainAt.cons partMangrove9b19n632k31_31_14 (ChainAt.cons partMangrove9b19n632k31_31_15 (ChainAt.cons partMangrove9b19n632k31_31_16 (ChainAt.cons partMangrove9b19n632k31_31_17 (ChainAt.cons partMangrove9b19n632k31_31_18 (ChainAt.cons partMangrove9b19n632k31_31_19 (ChainAt.cons partMangrove9b19n632k31_31_20 (ChainAt.cons partMangrove9b19n632k31_31_21 (ChainAt.cons partMangrove9b19n632k31_31_22 (ChainAt.cons partMangrove9b19n632k31_31_23 (ChainAt.cons partMangrove9b19n632k31_31_24 (ChainAt.endAt partMangrove9b19n632k31_31_25)))))))))))))))))))))))))

theorem tableMangrove9b19n632k31 : Table policyMangrove9b19n632k31 31 31 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove9b19n632k31_31⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

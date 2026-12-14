module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 660 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove12b13n632k24 : Mid.Policy := ⟨632, 660, 24, 14, 11985, 96197, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove12b13n632k24_24_0 : entry policyMangrove12b13n632k24 24 24 254000 169627 1 1 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_1 : entry policyMangrove12b13n632k24 24 24 169627 110346 2 1 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_2 : entry policyMangrove12b13n632k24 24 24 110346 81252 3 1 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_3 : entry policyMangrove12b13n632k24 24 24 81252 62393 3 998 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_4 : entry policyMangrove12b13n632k24 24 24 62393 49009 4 998 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_5 : entry policyMangrove12b13n632k24 24 24 49009 43302 4 998 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_6 : entry policyMangrove12b13n632k24 24 24 43302 38674 5 998 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_7 : entry policyMangrove12b13n632k24 24 24 38674 36367 5 998 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_8 : entry policyMangrove12b13n632k24 24 24 36367 33995 5 998 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_9 : entry policyMangrove12b13n632k24 24 24 33995 32828 5 998 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_10 : entry policyMangrove12b13n632k24 24 24 32828 31579 5 998 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_11 : entry policyMangrove12b13n632k24 24 24 31579 30733 4 0 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_12 : entry policyMangrove12b13n632k24 24 24 30733 29486 4 0 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_13 : entry policyMangrove12b13n632k24 24 24 29486 27691 4 0 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_14 : entry policyMangrove12b13n632k24 24 24 27691 24272 4 0 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_15 : entry policyMangrove12b13n632k24 24 24 24272 18359 4 0 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_16 : entry policyMangrove12b13n632k24 24 24 18359 11223 3 0 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_17 : entry policyMangrove12b13n632k24 24 24 11223 3805 2 0 = true := by decide +kernel

private theorem partMangrove12b13n632k24_24_18 : entry policyMangrove12b13n632k24 24 24 3805 0 1 1 = true := by decide +kernel

theorem cMangrove12b13n632k24_24 : Covers policyMangrove12b13n632k24 24 24 :=
  ChainAt.cons partMangrove12b13n632k24_24_0 (ChainAt.cons partMangrove12b13n632k24_24_1 (ChainAt.cons partMangrove12b13n632k24_24_2 (ChainAt.cons partMangrove12b13n632k24_24_3 (ChainAt.cons partMangrove12b13n632k24_24_4 (ChainAt.cons partMangrove12b13n632k24_24_5 (ChainAt.cons partMangrove12b13n632k24_24_6 (ChainAt.cons partMangrove12b13n632k24_24_7 (ChainAt.cons partMangrove12b13n632k24_24_8 (ChainAt.cons partMangrove12b13n632k24_24_9 (ChainAt.cons partMangrove12b13n632k24_24_10 (ChainAt.cons partMangrove12b13n632k24_24_11 (ChainAt.cons partMangrove12b13n632k24_24_12 (ChainAt.cons partMangrove12b13n632k24_24_13 (ChainAt.cons partMangrove12b13n632k24_24_14 (ChainAt.cons partMangrove12b13n632k24_24_15 (ChainAt.cons partMangrove12b13n632k24_24_16 (ChainAt.cons partMangrove12b13n632k24_24_17 (ChainAt.endAt partMangrove12b13n632k24_24_18))))))))))))))))))

theorem tableMangrove12b13n632k24 : Table policyMangrove12b13n632k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove12b13n632k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

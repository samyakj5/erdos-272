module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b13n632k30 : Mid.Policy := ⟨632, 689, 30, 14, 13506, 89720, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove6b13n632k30_30_0 : entry policyMangrove6b13n632k30 30 30 254000 185598 1 1 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_1 : entry policyMangrove6b13n632k30 30 30 185598 117877 2 1 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_2 : entry policyMangrove6b13n632k30 30 30 117877 86579 3 1 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_3 : entry policyMangrove6b13n632k30 30 30 86579 65118 4 998 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_4 : entry policyMangrove6b13n632k30 30 30 65118 58094 4 998 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_5 : entry policyMangrove6b13n632k30 30 30 58094 53079 5 998 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_6 : entry policyMangrove6b13n632k30 30 30 53079 50820 5 998 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_7 : entry policyMangrove6b13n632k30 30 30 50820 49273 5 998 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_8 : entry policyMangrove6b13n632k30 30 30 49273 48220 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_9 : entry policyMangrove6b13n632k30 30 30 48220 47225 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_10 : entry policyMangrove6b13n632k30 30 30 47225 45729 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_11 : entry policyMangrove6b13n632k30 30 30 45729 44256 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_12 : entry policyMangrove6b13n632k30 30 30 44256 42836 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_13 : entry policyMangrove6b13n632k30 30 30 42836 40940 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_14 : entry policyMangrove6b13n632k30 30 30 40940 39012 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_15 : entry policyMangrove6b13n632k30 30 30 39012 36628 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_16 : entry policyMangrove6b13n632k30 30 30 36628 34191 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_17 : entry policyMangrove6b13n632k30 30 30 34191 31073 5 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_18 : entry policyMangrove6b13n632k30 30 30 31073 27588 4 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_19 : entry policyMangrove6b13n632k30 30 30 27588 22756 4 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_20 : entry policyMangrove6b13n632k30 30 30 22756 16791 4 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_21 : entry policyMangrove6b13n632k30 30 30 16791 10767 3 0 = true := by decide +kernel

private theorem partMangrove6b13n632k30_30_22 : entry policyMangrove6b13n632k30 30 30 10767 0 3 0 = true := by decide +kernel

theorem cMangrove6b13n632k30_30 : Covers policyMangrove6b13n632k30 30 30 :=
  ChainAt.cons partMangrove6b13n632k30_30_0 (ChainAt.cons partMangrove6b13n632k30_30_1 (ChainAt.cons partMangrove6b13n632k30_30_2 (ChainAt.cons partMangrove6b13n632k30_30_3 (ChainAt.cons partMangrove6b13n632k30_30_4 (ChainAt.cons partMangrove6b13n632k30_30_5 (ChainAt.cons partMangrove6b13n632k30_30_6 (ChainAt.cons partMangrove6b13n632k30_30_7 (ChainAt.cons partMangrove6b13n632k30_30_8 (ChainAt.cons partMangrove6b13n632k30_30_9 (ChainAt.cons partMangrove6b13n632k30_30_10 (ChainAt.cons partMangrove6b13n632k30_30_11 (ChainAt.cons partMangrove6b13n632k30_30_12 (ChainAt.cons partMangrove6b13n632k30_30_13 (ChainAt.cons partMangrove6b13n632k30_30_14 (ChainAt.cons partMangrove6b13n632k30_30_15 (ChainAt.cons partMangrove6b13n632k30_30_16 (ChainAt.cons partMangrove6b13n632k30_30_17 (ChainAt.cons partMangrove6b13n632k30_30_18 (ChainAt.cons partMangrove6b13n632k30_30_19 (ChainAt.cons partMangrove6b13n632k30_30_20 (ChainAt.cons partMangrove6b13n632k30_30_21 (ChainAt.endAt partMangrove6b13n632k30_30_22))))))))))))))))))))))

theorem tableMangrove6b13n632k30 : Table policyMangrove6b13n632k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b13n632k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

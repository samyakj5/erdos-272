module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove14b18n632k30 : Mid.Policy := ⟨632, 689, 30, 19, 13506, 98590, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove14b18n632k30_30_0 : entry policyMangrove14b18n632k30 30 30 254000 173479 3 1 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_1 : entry policyMangrove14b18n632k30 30 30 173479 150241 4 1 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_2 : entry policyMangrove14b18n632k30 30 30 150241 140066 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_3 : entry policyMangrove14b18n632k30 30 30 140066 133781 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_4 : entry policyMangrove14b18n632k30 30 30 133781 129734 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_5 : entry policyMangrove14b18n632k30 30 30 129734 127320 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_6 : entry policyMangrove14b18n632k30 30 30 127320 125561 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_7 : entry policyMangrove14b18n632k30 30 30 125561 124498 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_8 : entry policyMangrove14b18n632k30 30 30 124498 116138 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_9 : entry policyMangrove14b18n632k30 30 30 116138 105881 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_10 : entry policyMangrove14b18n632k30 30 30 105881 91831 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_11 : entry policyMangrove14b18n632k30 30 30 91831 79495 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_12 : entry policyMangrove14b18n632k30 30 30 79495 68541 5 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_13 : entry policyMangrove14b18n632k30 30 30 68541 60855 4 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_14 : entry policyMangrove14b18n632k30 30 30 60855 53251 4 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_15 : entry policyMangrove14b18n632k30 30 30 53251 45211 4 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_16 : entry policyMangrove14b18n632k30 30 30 45211 36211 4 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_17 : entry policyMangrove14b18n632k30 30 30 36211 25962 4 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_18 : entry policyMangrove14b18n632k30 30 30 25962 16101 3 0 = true := by decide +kernel

private theorem partMangrove14b18n632k30_30_19 : entry policyMangrove14b18n632k30 30 30 16101 0 3 0 = true := by decide +kernel

theorem cMangrove14b18n632k30_30 : Covers policyMangrove14b18n632k30 30 30 :=
  ChainAt.cons partMangrove14b18n632k30_30_0 (ChainAt.cons partMangrove14b18n632k30_30_1 (ChainAt.cons partMangrove14b18n632k30_30_2 (ChainAt.cons partMangrove14b18n632k30_30_3 (ChainAt.cons partMangrove14b18n632k30_30_4 (ChainAt.cons partMangrove14b18n632k30_30_5 (ChainAt.cons partMangrove14b18n632k30_30_6 (ChainAt.cons partMangrove14b18n632k30_30_7 (ChainAt.cons partMangrove14b18n632k30_30_8 (ChainAt.cons partMangrove14b18n632k30_30_9 (ChainAt.cons partMangrove14b18n632k30_30_10 (ChainAt.cons partMangrove14b18n632k30_30_11 (ChainAt.cons partMangrove14b18n632k30_30_12 (ChainAt.cons partMangrove14b18n632k30_30_13 (ChainAt.cons partMangrove14b18n632k30_30_14 (ChainAt.cons partMangrove14b18n632k30_30_15 (ChainAt.cons partMangrove14b18n632k30_30_16 (ChainAt.cons partMangrove14b18n632k30_30_17 (ChainAt.cons partMangrove14b18n632k30_30_18 (ChainAt.endAt partMangrove14b18n632k30_30_19)))))))))))))))))))

theorem tableMangrove14b18n632k30 : Table policyMangrove14b18n632k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove14b18n632k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 604 through 631 with witness sizes from 30 to 30. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove8b16n604k30 : Mid.Policy := ⟨604, 631, 30, 17, 13932, 92678, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove8b16n604k30_30_0 : entry policyMangrove8b16n604k30 30 30 254000 189693 2 1 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_1 : entry policyMangrove8b16n604k30 30 30 189693 150906 3 1 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_2 : entry policyMangrove8b16n604k30 30 30 150906 131264 4 1 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_3 : entry policyMangrove8b16n604k30 30 30 131264 125219 5 1 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_4 : entry policyMangrove8b16n604k30 30 30 125219 124375 5 1 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_5 : entry policyMangrove8b16n604k30 30 30 124375 116000 5 1 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_6 : entry policyMangrove8b16n604k30 30 30 116000 107794 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_7 : entry policyMangrove8b16n604k30 30 30 107794 96807 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_8 : entry policyMangrove8b16n604k30 30 30 96807 87284 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_9 : entry policyMangrove8b16n604k30 30 30 87284 79208 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_10 : entry policyMangrove8b16n604k30 30 30 79208 72305 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_11 : entry policyMangrove8b16n604k30 30 30 72305 66289 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_12 : entry policyMangrove8b16n604k30 30 30 66289 60782 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_13 : entry policyMangrove8b16n604k30 30 30 60782 55674 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_14 : entry policyMangrove8b16n604k30 30 30 55674 50604 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_15 : entry policyMangrove8b16n604k30 30 30 50604 45491 5 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_16 : entry policyMangrove8b16n604k30 30 30 45491 41191 4 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_17 : entry policyMangrove8b16n604k30 30 30 41191 36856 4 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_18 : entry policyMangrove8b16n604k30 30 30 36856 31645 4 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_19 : entry policyMangrove8b16n604k30 30 30 31645 24517 4 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_20 : entry policyMangrove8b16n604k30 30 30 24517 16254 4 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_21 : entry policyMangrove8b16n604k30 30 30 16254 6293 3 0 = true := by decide +kernel

private theorem partMangrove8b16n604k30_30_22 : entry policyMangrove8b16n604k30 30 30 6293 0 2 0 = true := by decide +kernel

theorem cMangrove8b16n604k30_30 : Covers policyMangrove8b16n604k30 30 30 :=
  ChainAt.cons partMangrove8b16n604k30_30_0 (ChainAt.cons partMangrove8b16n604k30_30_1 (ChainAt.cons partMangrove8b16n604k30_30_2 (ChainAt.cons partMangrove8b16n604k30_30_3 (ChainAt.cons partMangrove8b16n604k30_30_4 (ChainAt.cons partMangrove8b16n604k30_30_5 (ChainAt.cons partMangrove8b16n604k30_30_6 (ChainAt.cons partMangrove8b16n604k30_30_7 (ChainAt.cons partMangrove8b16n604k30_30_8 (ChainAt.cons partMangrove8b16n604k30_30_9 (ChainAt.cons partMangrove8b16n604k30_30_10 (ChainAt.cons partMangrove8b16n604k30_30_11 (ChainAt.cons partMangrove8b16n604k30_30_12 (ChainAt.cons partMangrove8b16n604k30_30_13 (ChainAt.cons partMangrove8b16n604k30_30_14 (ChainAt.cons partMangrove8b16n604k30_30_15 (ChainAt.cons partMangrove8b16n604k30_30_16 (ChainAt.cons partMangrove8b16n604k30_30_17 (ChainAt.cons partMangrove8b16n604k30_30_18 (ChainAt.cons partMangrove8b16n604k30_30_19 (ChainAt.cons partMangrove8b16n604k30_30_20 (ChainAt.cons partMangrove8b16n604k30_30_21 (ChainAt.endAt partMangrove8b16n604k30_30_22))))))))))))))))))))))

theorem tableMangrove8b16n604k30 : Table policyMangrove8b16n604k30 30 30 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove8b16n604k30_30⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

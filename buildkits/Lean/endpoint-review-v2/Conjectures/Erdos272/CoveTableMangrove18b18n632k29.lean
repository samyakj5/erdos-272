module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 660 with witness sizes from 29 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove18b18n632k29 : Mid.Policy := ⟨632, 660, 29, 19, 13163, 101877, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove18b18n632k29_29_0 : entry policyMangrove18b18n632k29 29 29 254000 171225 3 1 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_1 : entry policyMangrove18b18n632k29 29 29 171225 147687 4 1 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_2 : entry policyMangrove18b18n632k29 29 29 147687 138121 5 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_3 : entry policyMangrove18b18n632k29 29 29 138121 129081 5 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_4 : entry policyMangrove18b18n632k29 29 29 129081 123426 5 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_5 : entry policyMangrove18b18n632k29 29 29 123426 111287 5 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_6 : entry policyMangrove18b18n632k29 29 29 111287 97512 5 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_7 : entry policyMangrove18b18n632k29 29 29 97512 84971 4 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_8 : entry policyMangrove18b18n632k29 29 29 84971 72923 4 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_9 : entry policyMangrove18b18n632k29 29 29 72923 61259 4 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_10 : entry policyMangrove18b18n632k29 29 29 61259 49593 4 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_11 : entry policyMangrove18b18n632k29 29 29 49593 37218 4 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_12 : entry policyMangrove18b18n632k29 29 29 37218 22823 4 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_13 : entry policyMangrove18b18n632k29 29 29 22823 7455 3 0 = true := by decide +kernel

private theorem partMangrove18b18n632k29_29_14 : entry policyMangrove18b18n632k29 29 29 7455 0 2 0 = true := by decide +kernel

theorem cMangrove18b18n632k29_29 : Covers policyMangrove18b18n632k29 29 29 :=
  ChainAt.cons partMangrove18b18n632k29_29_0 (ChainAt.cons partMangrove18b18n632k29_29_1 (ChainAt.cons partMangrove18b18n632k29_29_2 (ChainAt.cons partMangrove18b18n632k29_29_3 (ChainAt.cons partMangrove18b18n632k29_29_4 (ChainAt.cons partMangrove18b18n632k29_29_5 (ChainAt.cons partMangrove18b18n632k29_29_6 (ChainAt.cons partMangrove18b18n632k29_29_7 (ChainAt.cons partMangrove18b18n632k29_29_8 (ChainAt.cons partMangrove18b18n632k29_29_9 (ChainAt.cons partMangrove18b18n632k29_29_10 (ChainAt.cons partMangrove18b18n632k29_29_11 (ChainAt.cons partMangrove18b18n632k29_29_12 (ChainAt.cons partMangrove18b18n632k29_29_13 (ChainAt.endAt partMangrove18b18n632k29_29_14))))))))))))))

theorem tableMangrove18b18n632k29 : Table policyMangrove18b18n632k29 29 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove18b18n632k29_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

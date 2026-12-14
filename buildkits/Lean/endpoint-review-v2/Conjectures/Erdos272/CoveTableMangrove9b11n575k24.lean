module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove9b11n575k24 : Mid.Policy := ⟨575, 631, 24, 12, 13424, 93242, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove9b11n575k24_24_0 : entry policyMangrove9b11n575k24 24 24 254000 122412 1 1 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_1 : entry policyMangrove9b11n575k24 24 24 122412 81374 2 1 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_2 : entry policyMangrove9b11n575k24 24 24 81374 64781 2 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_3 : entry policyMangrove9b11n575k24 24 24 64781 47901 3 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_4 : entry policyMangrove9b11n575k24 24 24 47901 37993 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_5 : entry policyMangrove9b11n575k24 24 24 37993 32106 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_6 : entry policyMangrove9b11n575k24 24 24 32106 28592 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_7 : entry policyMangrove9b11n575k24 24 24 28592 26125 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_8 : entry policyMangrove9b11n575k24 24 24 26125 24094 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_9 : entry policyMangrove9b11n575k24 24 24 24094 22224 5 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_10 : entry policyMangrove9b11n575k24 24 24 22224 20380 5 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_11 : entry policyMangrove9b11n575k24 24 24 20380 19055 5 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_12 : entry policyMangrove9b11n575k24 24 24 19055 17409 5 998 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_13 : entry policyMangrove9b11n575k24 24 24 17409 15150 4 0 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_14 : entry policyMangrove9b11n575k24 24 24 15150 11248 4 0 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_15 : entry policyMangrove9b11n575k24 24 24 11248 2464 3 0 = true := by decide +kernel

private theorem partMangrove9b11n575k24_24_16 : entry policyMangrove9b11n575k24 24 24 2464 0 1 1 = true := by decide +kernel

theorem cMangrove9b11n575k24_24 : Covers policyMangrove9b11n575k24 24 24 :=
  ChainAt.cons partMangrove9b11n575k24_24_0 (ChainAt.cons partMangrove9b11n575k24_24_1 (ChainAt.cons partMangrove9b11n575k24_24_2 (ChainAt.cons partMangrove9b11n575k24_24_3 (ChainAt.cons partMangrove9b11n575k24_24_4 (ChainAt.cons partMangrove9b11n575k24_24_5 (ChainAt.cons partMangrove9b11n575k24_24_6 (ChainAt.cons partMangrove9b11n575k24_24_7 (ChainAt.cons partMangrove9b11n575k24_24_8 (ChainAt.cons partMangrove9b11n575k24_24_9 (ChainAt.cons partMangrove9b11n575k24_24_10 (ChainAt.cons partMangrove9b11n575k24_24_11 (ChainAt.cons partMangrove9b11n575k24_24_12 (ChainAt.cons partMangrove9b11n575k24_24_13 (ChainAt.cons partMangrove9b11n575k24_24_14 (ChainAt.cons partMangrove9b11n575k24_24_15 (ChainAt.endAt partMangrove9b11n575k24_24_16))))))))))))))))

theorem tableMangrove9b11n575k24 : Table policyMangrove9b11n575k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove9b11n575k24_24⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

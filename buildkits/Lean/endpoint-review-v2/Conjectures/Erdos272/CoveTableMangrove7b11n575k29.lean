module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 29 to 29. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove7b11n575k29 : Mid.Policy := ⟨575, 631, 29, 12, 14721, 91083, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove7b11n575k29_29_0 : entry policyMangrove7b11n575k29 29 29 254000 133266 1 1 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_1 : entry policyMangrove7b11n575k29 29 29 133266 89892 2 1 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_2 : entry policyMangrove7b11n575k29 29 29 89892 73069 2 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_3 : entry policyMangrove7b11n575k29 29 29 73069 54879 3 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_4 : entry policyMangrove7b11n575k29 29 29 54879 44138 4 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_5 : entry policyMangrove7b11n575k29 29 29 44138 38781 4 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_6 : entry policyMangrove7b11n575k29 29 29 38781 35377 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_7 : entry policyMangrove7b11n575k29 29 29 35377 33335 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_8 : entry policyMangrove7b11n575k29 29 29 33335 31782 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_9 : entry policyMangrove7b11n575k29 29 29 31782 31066 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_10 : entry policyMangrove7b11n575k29 29 29 31066 30732 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_11 : entry policyMangrove7b11n575k29 29 29 30732 30589 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_12 : entry policyMangrove7b11n575k29 29 29 30589 29854 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_13 : entry policyMangrove7b11n575k29 29 29 29854 29468 5 998 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_14 : entry policyMangrove7b11n575k29 29 29 29468 29114 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_15 : entry policyMangrove7b11n575k29 29 29 29114 28695 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_16 : entry policyMangrove7b11n575k29 29 29 28695 28119 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_17 : entry policyMangrove7b11n575k29 29 29 28119 27422 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_18 : entry policyMangrove7b11n575k29 29 29 27422 26607 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_19 : entry policyMangrove7b11n575k29 29 29 26607 25649 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_20 : entry policyMangrove7b11n575k29 29 29 25649 24394 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_21 : entry policyMangrove7b11n575k29 29 29 24394 22809 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_22 : entry policyMangrove7b11n575k29 29 29 22809 20813 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_23 : entry policyMangrove7b11n575k29 29 29 20813 18260 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_24 : entry policyMangrove7b11n575k29 29 29 18260 14041 4 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_25 : entry policyMangrove7b11n575k29 29 29 14041 8165 3 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_26 : entry policyMangrove7b11n575k29 29 29 8165 3027 2 0 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_27 : entry policyMangrove7b11n575k29 29 29 3027 1361 1 1 = true := by decide +kernel

private theorem partMangrove7b11n575k29_29_28 : entry policyMangrove7b11n575k29 29 29 1361 0 1 1 = true := by decide +kernel

theorem cMangrove7b11n575k29_29 : Covers policyMangrove7b11n575k29 29 29 :=
  ChainAt.cons partMangrove7b11n575k29_29_0 (ChainAt.cons partMangrove7b11n575k29_29_1 (ChainAt.cons partMangrove7b11n575k29_29_2 (ChainAt.cons partMangrove7b11n575k29_29_3 (ChainAt.cons partMangrove7b11n575k29_29_4 (ChainAt.cons partMangrove7b11n575k29_29_5 (ChainAt.cons partMangrove7b11n575k29_29_6 (ChainAt.cons partMangrove7b11n575k29_29_7 (ChainAt.cons partMangrove7b11n575k29_29_8 (ChainAt.cons partMangrove7b11n575k29_29_9 (ChainAt.cons partMangrove7b11n575k29_29_10 (ChainAt.cons partMangrove7b11n575k29_29_11 (ChainAt.cons partMangrove7b11n575k29_29_12 (ChainAt.cons partMangrove7b11n575k29_29_13 (ChainAt.cons partMangrove7b11n575k29_29_14 (ChainAt.cons partMangrove7b11n575k29_29_15 (ChainAt.cons partMangrove7b11n575k29_29_16 (ChainAt.cons partMangrove7b11n575k29_29_17 (ChainAt.cons partMangrove7b11n575k29_29_18 (ChainAt.cons partMangrove7b11n575k29_29_19 (ChainAt.cons partMangrove7b11n575k29_29_20 (ChainAt.cons partMangrove7b11n575k29_29_21 (ChainAt.cons partMangrove7b11n575k29_29_22 (ChainAt.cons partMangrove7b11n575k29_29_23 (ChainAt.cons partMangrove7b11n575k29_29_24 (ChainAt.cons partMangrove7b11n575k29_29_25 (ChainAt.cons partMangrove7b11n575k29_29_26 (ChainAt.cons partMangrove7b11n575k29_29_27 (ChainAt.endAt partMangrove7b11n575k29_29_28))))))))))))))))))))))))))))

theorem tableMangrove7b11n575k29 : Table policyMangrove7b11n575k29 29 29 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove7b11n575k29_29⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

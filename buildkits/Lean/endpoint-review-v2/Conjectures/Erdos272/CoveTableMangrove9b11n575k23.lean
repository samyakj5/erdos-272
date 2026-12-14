module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 575 through 631 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove9b11n575k23 : Mid.Policy := ⟨575, 631, 23, 12, 13226, 93160, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove9b11n575k23_23_0 : entry policyMangrove9b11n575k23 23 23 254000 120754 1 1 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_1 : entry policyMangrove9b11n575k23 23 23 120754 82187 2 1 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_2 : entry policyMangrove9b11n575k23 23 23 82187 64754 2 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_3 : entry policyMangrove9b11n575k23 23 23 64754 47855 3 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_4 : entry policyMangrove9b11n575k23 23 23 47855 40999 3 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_5 : entry policyMangrove9b11n575k23 23 23 40999 34246 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_6 : entry policyMangrove9b11n575k23 23 23 34246 30131 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_7 : entry policyMangrove9b11n575k23 23 23 30131 27304 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_8 : entry policyMangrove9b11n575k23 23 23 27304 25119 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_9 : entry policyMangrove9b11n575k23 23 23 25119 23932 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_10 : entry policyMangrove9b11n575k23 23 23 23932 22456 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_11 : entry policyMangrove9b11n575k23 23 23 22456 21172 5 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_12 : entry policyMangrove9b11n575k23 23 23 21172 19962 4 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_13 : entry policyMangrove9b11n575k23 23 23 19962 18680 5 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_14 : entry policyMangrove9b11n575k23 23 23 18680 17807 5 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_15 : entry policyMangrove9b11n575k23 23 23 17807 16332 5 998 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_16 : entry policyMangrove9b11n575k23 23 23 16332 14979 4 0 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_17 : entry policyMangrove9b11n575k23 23 23 14979 12431 4 0 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_18 : entry policyMangrove9b11n575k23 23 23 12431 6421 3 0 = true := by decide +kernel

private theorem partMangrove9b11n575k23_23_19 : entry policyMangrove9b11n575k23 23 23 6421 0 2 0 = true := by decide +kernel

theorem cMangrove9b11n575k23_23 : Covers policyMangrove9b11n575k23 23 23 :=
  ChainAt.cons partMangrove9b11n575k23_23_0 (ChainAt.cons partMangrove9b11n575k23_23_1 (ChainAt.cons partMangrove9b11n575k23_23_2 (ChainAt.cons partMangrove9b11n575k23_23_3 (ChainAt.cons partMangrove9b11n575k23_23_4 (ChainAt.cons partMangrove9b11n575k23_23_5 (ChainAt.cons partMangrove9b11n575k23_23_6 (ChainAt.cons partMangrove9b11n575k23_23_7 (ChainAt.cons partMangrove9b11n575k23_23_8 (ChainAt.cons partMangrove9b11n575k23_23_9 (ChainAt.cons partMangrove9b11n575k23_23_10 (ChainAt.cons partMangrove9b11n575k23_23_11 (ChainAt.cons partMangrove9b11n575k23_23_12 (ChainAt.cons partMangrove9b11n575k23_23_13 (ChainAt.cons partMangrove9b11n575k23_23_14 (ChainAt.cons partMangrove9b11n575k23_23_15 (ChainAt.cons partMangrove9b11n575k23_23_16 (ChainAt.cons partMangrove9b11n575k23_23_17 (ChainAt.cons partMangrove9b11n575k23_23_18 (ChainAt.endAt partMangrove9b11n575k23_23_19)))))))))))))))))))

theorem tableMangrove9b11n575k23 : Table policyMangrove9b11n575k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove9b11n575k23_23⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

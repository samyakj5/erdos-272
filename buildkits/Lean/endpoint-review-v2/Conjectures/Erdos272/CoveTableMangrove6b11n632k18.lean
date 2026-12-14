module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 632 through 689 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b11n632k18 : Mid.Policy := ⟨632, 689, 18, 12, 10272, 88927, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove6b11n632k18_18_0 : entry policyMangrove6b11n632k18 18 18 254000 97783 1 1 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_1 : entry policyMangrove6b11n632k18 18 18 97783 61088 2 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_2 : entry policyMangrove6b11n632k18 18 18 61088 49790 2 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_3 : entry policyMangrove6b11n632k18 18 18 49790 37390 3 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_4 : entry policyMangrove6b11n632k18 18 18 37390 31364 3 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_5 : entry policyMangrove6b11n632k18 18 18 31364 28303 3 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_6 : entry policyMangrove6b11n632k18 18 18 28303 24483 4 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_7 : entry policyMangrove6b11n632k18 18 18 24483 20504 4 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_8 : entry policyMangrove6b11n632k18 18 18 20504 16926 4 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_9 : entry policyMangrove6b11n632k18 18 18 16926 12667 4 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_10 : entry policyMangrove6b11n632k18 18 18 12667 7553 4 998 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_11 : entry policyMangrove6b11n632k18 18 18 7553 3253 3 0 = true := by decide +kernel

private theorem partMangrove6b11n632k18_18_12 : entry policyMangrove6b11n632k18 18 18 3253 0 2 0 = true := by decide +kernel

theorem cMangrove6b11n632k18_18 : Covers policyMangrove6b11n632k18 18 18 :=
  ChainAt.cons partMangrove6b11n632k18_18_0 (ChainAt.cons partMangrove6b11n632k18_18_1 (ChainAt.cons partMangrove6b11n632k18_18_2 (ChainAt.cons partMangrove6b11n632k18_18_3 (ChainAt.cons partMangrove6b11n632k18_18_4 (ChainAt.cons partMangrove6b11n632k18_18_5 (ChainAt.cons partMangrove6b11n632k18_18_6 (ChainAt.cons partMangrove6b11n632k18_18_7 (ChainAt.cons partMangrove6b11n632k18_18_8 (ChainAt.cons partMangrove6b11n632k18_18_9 (ChainAt.cons partMangrove6b11n632k18_18_10 (ChainAt.cons partMangrove6b11n632k18_18_11 (ChainAt.endAt partMangrove6b11n632k18_18_12))))))))))))

theorem tableMangrove6b11n632k18 : Table policyMangrove6b11n632k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b11n632k18_18⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

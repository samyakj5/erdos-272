module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 579 through 631 with witness sizes from 37 to 37. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyMangrove6b23n579k37 : Mid.Policy := ⟨579, 631, 37, 24, 16255, 87013, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partMangrove6b23n579k37_37_0 : entry policyMangrove6b23n579k37 37 37 254000 164771 3 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_1 : entry policyMangrove6b23n579k37 37 37 164771 136169 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_2 : entry policyMangrove6b23n579k37 37 37 136169 120865 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_3 : entry policyMangrove6b23n579k37 37 37 120865 104986 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_4 : entry policyMangrove6b23n579k37 37 37 104986 89186 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_5 : entry policyMangrove6b23n579k37 37 37 89186 77608 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_6 : entry policyMangrove6b23n579k37 37 37 77608 68700 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_7 : entry policyMangrove6b23n579k37 37 37 68700 59896 5 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_8 : entry policyMangrove6b23n579k37 37 37 59896 54313 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_9 : entry policyMangrove6b23n579k37 37 37 54313 48288 5 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_10 : entry policyMangrove6b23n579k37 37 37 48288 43873 5 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_11 : entry policyMangrove6b23n579k37 37 37 43873 40238 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_12 : entry policyMangrove6b23n579k37 37 37 40238 36464 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_13 : entry policyMangrove6b23n579k37 37 37 36464 32104 5 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_14 : entry policyMangrove6b23n579k37 37 37 32104 28437 5 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_15 : entry policyMangrove6b23n579k37 37 37 28437 25995 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_16 : entry policyMangrove6b23n579k37 37 37 25995 23696 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_17 : entry policyMangrove6b23n579k37 37 37 23696 20719 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_18 : entry policyMangrove6b23n579k37 37 37 20719 15990 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_19 : entry policyMangrove6b23n579k37 37 37 15990 10760 4 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_20 : entry policyMangrove6b23n579k37 37 37 10760 6003 3 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_21 : entry policyMangrove6b23n579k37 37 37 6003 2600 2 0 = true := by decide +kernel

private theorem partMangrove6b23n579k37_37_22 : entry policyMangrove6b23n579k37 37 37 2600 0 2 0 = true := by decide +kernel

theorem cMangrove6b23n579k37_37 : Covers policyMangrove6b23n579k37 37 37 :=
  ChainAt.cons partMangrove6b23n579k37_37_0 (ChainAt.cons partMangrove6b23n579k37_37_1 (ChainAt.cons partMangrove6b23n579k37_37_2 (ChainAt.cons partMangrove6b23n579k37_37_3 (ChainAt.cons partMangrove6b23n579k37_37_4 (ChainAt.cons partMangrove6b23n579k37_37_5 (ChainAt.cons partMangrove6b23n579k37_37_6 (ChainAt.cons partMangrove6b23n579k37_37_7 (ChainAt.cons partMangrove6b23n579k37_37_8 (ChainAt.cons partMangrove6b23n579k37_37_9 (ChainAt.cons partMangrove6b23n579k37_37_10 (ChainAt.cons partMangrove6b23n579k37_37_11 (ChainAt.cons partMangrove6b23n579k37_37_12 (ChainAt.cons partMangrove6b23n579k37_37_13 (ChainAt.cons partMangrove6b23n579k37_37_14 (ChainAt.cons partMangrove6b23n579k37_37_15 (ChainAt.cons partMangrove6b23n579k37_37_16 (ChainAt.cons partMangrove6b23n579k37_37_17 (ChainAt.cons partMangrove6b23n579k37_37_18 (ChainAt.cons partMangrove6b23n579k37_37_19 (ChainAt.cons partMangrove6b23n579k37_37_20 (ChainAt.cons partMangrove6b23n579k37_37_21 (ChainAt.endAt partMangrove6b23n579k37_37_22))))))))))))))))))))))

theorem tableMangrove6b23n579k37 : Table policyMangrove6b23n579k37 37 37 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cMangrove6b23n579k37_37⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

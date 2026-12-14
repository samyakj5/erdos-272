module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1161 through 1199 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1161k20 : Mid.Policy := ⟨1161, 1199, 7, 5, 8705, 95201, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1161k20 : WorstPoint.checkGains 20 49328 1161 39 = true := by decide +kernel

private theorem partBoth1161k20_20_0 : entry policyBoth1161k20 20 20 254000 239855 1 1 = true := by decide +kernel

private theorem partBoth1161k20_20_1 : entry policyBoth1161k20 20 20 239855 132501 2 1 = true := by decide +kernel

private theorem partBoth1161k20_20_2 : entry policyBoth1161k20 20 20 132501 99653 3 1 = true := by decide +kernel

private theorem partBoth1161k20_20_3 : entry policyBoth1161k20 20 20 99653 76816 3 1 = true := by decide +kernel

private theorem partBoth1161k20_20_4 : entry policyBoth1161k20 20 20 76816 57636 4 1 = true := by decide +kernel

private theorem partBoth1161k20_20_5 : entry policyBoth1161k20 20 20 57636 47781 4 1 = true := by decide +kernel

private theorem partBoth1161k20_20_6 : entry policyBoth1161k20 20 20 47781 41995 4 1 = true := by decide +kernel

private theorem partBoth1161k20_20_7 : entry policyBoth1161k20 20 20 41995 36831 5 1 = true := by decide +kernel

private theorem partBoth1161k20_20_8 : entry policyBoth1161k20 20 20 36831 33080 5 1 = true := by decide +kernel

private theorem partBoth1161k20_20_9 : entry policyBoth1161k20 20 20 33080 30165 5 1 = true := by decide +kernel

private theorem partBoth1161k20_20_10 : entry policyBoth1161k20 20 20 30165 27823 5 1 = true := by decide +kernel

private theorem partBoth1161k20_20_11 : entry policyBoth1161k20 20 20 27823 26091 5 1 = true := by decide +kernel

private theorem partBoth1161k20_20_12 : entry policyBoth1161k20 20 20 26091 24644 4 0 = true := by decide +kernel

private theorem partBoth1161k20_20_13 : entry policyBoth1161k20 20 20 24644 21210 4 0 = true := by decide +kernel

private theorem partBoth1161k20_20_14 : entry policyBoth1161k20 20 20 21210 11627 4 0 = true := by decide +kernel

private theorem partBoth1161k20_20_15 : entry policyBoth1161k20 20 20 11627 4152 2 0 = true := by decide +kernel

private theorem partBoth1161k20_20_16 : entry policyBoth1161k20 20 20 4152 0 1 1 = true := by decide +kernel

theorem cBoth1161k20_20 : Covers policyBoth1161k20 20 20 :=
  ChainAt.cons partBoth1161k20_20_0 (ChainAt.cons partBoth1161k20_20_1 (ChainAt.cons partBoth1161k20_20_2 (ChainAt.cons partBoth1161k20_20_3 (ChainAt.cons partBoth1161k20_20_4 (ChainAt.cons partBoth1161k20_20_5 (ChainAt.cons partBoth1161k20_20_6 (ChainAt.cons partBoth1161k20_20_7 (ChainAt.cons partBoth1161k20_20_8 (ChainAt.cons partBoth1161k20_20_9 (ChainAt.cons partBoth1161k20_20_10 (ChainAt.cons partBoth1161k20_20_11 (ChainAt.cons partBoth1161k20_20_12 (ChainAt.cons partBoth1161k20_20_13 (ChainAt.cons partBoth1161k20_20_14 (ChainAt.cons partBoth1161k20_20_15 (ChainAt.endAt partBoth1161k20_20_16))))))))))))))))

theorem tableBoth1161k20 : Table policyBoth1161k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1161k20_20⟩

end Conjectures.Erdos272.ShortBound.Ascent

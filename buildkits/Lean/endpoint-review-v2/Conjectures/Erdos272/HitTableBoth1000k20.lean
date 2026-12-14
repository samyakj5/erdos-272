module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1007 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k20 : Mid.Policy := ⟨1000, 1007, 8, 5, 6792, 96518, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k20 : WorstPoint.checkGains 20 47569 1000 8 = true := by decide +kernel

private theorem partBoth1000k20_20_0 : entry policyBoth1000k20 20 20 254000 165455 2 1 = true := by decide +kernel

private theorem partBoth1000k20_20_1 : entry policyBoth1000k20 20 20 165455 121266 3 1 = true := by decide +kernel

private theorem partBoth1000k20_20_2 : entry policyBoth1000k20 20 20 121266 96554 4 1 = true := by decide +kernel

private theorem partBoth1000k20_20_3 : entry policyBoth1000k20 20 20 96554 76002 4 999 = true := by decide +kernel

private theorem partBoth1000k20_20_4 : entry policyBoth1000k20 20 20 76002 62503 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_5 : entry policyBoth1000k20 20 20 62503 54290 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_6 : entry policyBoth1000k20 20 20 54290 48993 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_7 : entry policyBoth1000k20 20 20 48993 45479 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_8 : entry policyBoth1000k20 20 20 45479 42984 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_9 : entry policyBoth1000k20 20 20 42984 41320 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_10 : entry policyBoth1000k20 20 20 41320 39921 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_11 : entry policyBoth1000k20 20 20 39921 39026 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_12 : entry policyBoth1000k20 20 20 39026 38431 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_13 : entry policyBoth1000k20 20 20 38431 37847 5 999 = true := by decide +kernel

private theorem partBoth1000k20_20_14 : entry policyBoth1000k20 20 20 37847 37287 5 0 = true := by decide +kernel

private theorem partBoth1000k20_20_15 : entry policyBoth1000k20 20 20 37287 36202 5 0 = true := by decide +kernel

private theorem partBoth1000k20_20_16 : entry policyBoth1000k20 20 20 36202 34601 4 0 = true := by decide +kernel

private theorem partBoth1000k20_20_17 : entry policyBoth1000k20 20 20 34601 31298 4 0 = true := by decide +kernel

private theorem partBoth1000k20_20_18 : entry policyBoth1000k20 20 20 31298 24284 4 0 = true := by decide +kernel

private theorem partBoth1000k20_20_19 : entry policyBoth1000k20 20 20 24284 8250 4 0 = true := by decide +kernel

private theorem partBoth1000k20_20_20 : entry policyBoth1000k20 20 20 8250 0 2 0 = true := by decide +kernel

theorem cBoth1000k20_20 : Covers policyBoth1000k20 20 20 :=
  ChainAt.cons partBoth1000k20_20_0 (ChainAt.cons partBoth1000k20_20_1 (ChainAt.cons partBoth1000k20_20_2 (ChainAt.cons partBoth1000k20_20_3 (ChainAt.cons partBoth1000k20_20_4 (ChainAt.cons partBoth1000k20_20_5 (ChainAt.cons partBoth1000k20_20_6 (ChainAt.cons partBoth1000k20_20_7 (ChainAt.cons partBoth1000k20_20_8 (ChainAt.cons partBoth1000k20_20_9 (ChainAt.cons partBoth1000k20_20_10 (ChainAt.cons partBoth1000k20_20_11 (ChainAt.cons partBoth1000k20_20_12 (ChainAt.cons partBoth1000k20_20_13 (ChainAt.cons partBoth1000k20_20_14 (ChainAt.cons partBoth1000k20_20_15 (ChainAt.cons partBoth1000k20_20_16 (ChainAt.cons partBoth1000k20_20_17 (ChainAt.cons partBoth1000k20_20_18 (ChainAt.cons partBoth1000k20_20_19 (ChainAt.endAt partBoth1000k20_20_20))))))))))))))))))))

theorem tableBoth1000k20 : Table policyBoth1000k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k20_20⟩

end Conjectures.Erdos272.ShortBound.HitCheck

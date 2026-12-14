module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1040 through 1079 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1040k20 : Mid.Policy := ⟨1040, 1079, 8, 5, 6614, 95839, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1040k20 : WorstPoint.checkGains 20 47666 1040 40 = true := by decide +kernel

private theorem partBoth1040k20_20_0 : entry policyBoth1040k20 20 20 254000 158577 2 1 = true := by decide +kernel

private theorem partBoth1040k20_20_1 : entry policyBoth1040k20 20 20 158577 117884 3 1 = true := by decide +kernel

private theorem partBoth1040k20_20_2 : entry policyBoth1040k20 20 20 117884 92312 4 1 = true := by decide +kernel

private theorem partBoth1040k20_20_3 : entry policyBoth1040k20 20 20 92312 71942 4 999 = true := by decide +kernel

private theorem partBoth1040k20_20_4 : entry policyBoth1040k20 20 20 71942 58631 5 999 = true := by decide +kernel

private theorem partBoth1040k20_20_5 : entry policyBoth1040k20 20 20 58631 50250 5 999 = true := by decide +kernel

private theorem partBoth1040k20_20_6 : entry policyBoth1040k20 20 20 50250 44561 5 999 = true := by decide +kernel

private theorem partBoth1040k20_20_7 : entry policyBoth1040k20 20 20 44561 40680 5 999 = true := by decide +kernel

private theorem partBoth1040k20_20_8 : entry policyBoth1040k20 20 20 40680 37927 5 999 = true := by decide +kernel

private theorem partBoth1040k20_20_9 : entry policyBoth1040k20 20 20 37927 35793 5 999 = true := by decide +kernel

private theorem partBoth1040k20_20_10 : entry policyBoth1040k20 20 20 35793 34121 5 999 = true := by decide +kernel

private theorem partBoth1040k20_20_11 : entry policyBoth1040k20 20 20 34121 32778 5 999 = true := by decide +kernel

private theorem partBoth1040k20_20_12 : entry policyBoth1040k20 20 20 32778 31571 5 0 = true := by decide +kernel

private theorem partBoth1040k20_20_13 : entry policyBoth1040k20 20 20 31571 29517 4 0 = true := by decide +kernel

private theorem partBoth1040k20_20_14 : entry policyBoth1040k20 20 20 29517 24851 4 0 = true := by decide +kernel

private theorem partBoth1040k20_20_15 : entry policyBoth1040k20 20 20 24851 13889 4 0 = true := by decide +kernel

private theorem partBoth1040k20_20_16 : entry policyBoth1040k20 20 20 13889 6790 2 0 = true := by decide +kernel

private theorem partBoth1040k20_20_17 : entry policyBoth1040k20 20 20 6790 0 2 0 = true := by decide +kernel

theorem cBoth1040k20_20 : Covers policyBoth1040k20 20 20 :=
  ChainAt.cons partBoth1040k20_20_0 (ChainAt.cons partBoth1040k20_20_1 (ChainAt.cons partBoth1040k20_20_2 (ChainAt.cons partBoth1040k20_20_3 (ChainAt.cons partBoth1040k20_20_4 (ChainAt.cons partBoth1040k20_20_5 (ChainAt.cons partBoth1040k20_20_6 (ChainAt.cons partBoth1040k20_20_7 (ChainAt.cons partBoth1040k20_20_8 (ChainAt.cons partBoth1040k20_20_9 (ChainAt.cons partBoth1040k20_20_10 (ChainAt.cons partBoth1040k20_20_11 (ChainAt.cons partBoth1040k20_20_12 (ChainAt.cons partBoth1040k20_20_13 (ChainAt.cons partBoth1040k20_20_14 (ChainAt.cons partBoth1040k20_20_15 (ChainAt.cons partBoth1040k20_20_16 (ChainAt.endAt partBoth1040k20_20_17)))))))))))))))))

theorem tableBoth1040k20 : Table policyBoth1040k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1040k20_20⟩

end Conjectures.Erdos272.ShortBound.HitCheck

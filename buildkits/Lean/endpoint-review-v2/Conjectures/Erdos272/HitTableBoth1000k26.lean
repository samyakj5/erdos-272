module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1079 with witness sizes from 26 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k26 : Mid.Policy := ⟨1000, 1079, 8, 5, 8265, 98215, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k26 : WorstPoint.checkGains 26 57921 1000 80 = true := by decide +kernel

private theorem partBoth1000k26_26_0 : entry policyBoth1000k26 26 27 254000 177946 4 1 = true := by decide +kernel

private theorem partBoth1000k26_26_1 : entry policyBoth1000k26 26 27 177946 154599 5 1 = true := by decide +kernel

private theorem partBoth1000k26_26_2 : entry policyBoth1000k26 26 27 154599 142983 6 0 = true := by decide +kernel

private theorem partBoth1000k26_26_3 : entry policyBoth1000k26 26 27 142983 133796 6 0 = true := by decide +kernel

private theorem partBoth1000k26_26_4 : entry policyBoth1000k26 26 27 133796 126524 6 0 = true := by decide +kernel

private theorem partBoth1000k26_26_5 : entry policyBoth1000k26 26 27 126524 120550 6 0 = true := by decide +kernel

private theorem partBoth1000k26_26_6 : entry policyBoth1000k26 26 27 120550 109407 5 0 = true := by decide +kernel

private theorem partBoth1000k26_26_7 : entry policyBoth1000k26 26 27 109407 91551 5 0 = true := by decide +kernel

private theorem partBoth1000k26_26_8 : entry policyBoth1000k26 26 27 91551 70813 5 0 = true := by decide +kernel

private theorem partBoth1000k26_26_9 : entry policyBoth1000k26 26 27 70813 50994 4 0 = true := by decide +kernel

private theorem partBoth1000k26_26_10 : entry policyBoth1000k26 26 27 50994 23447 4 0 = true := by decide +kernel

private theorem partBoth1000k26_26_11 : entry policyBoth1000k26 26 27 23447 4994 2 0 = true := by decide +kernel

private theorem partBoth1000k26_26_12 : entry policyBoth1000k26 26 27 4994 0 1 1 = true := by decide +kernel

theorem cBoth1000k26_26 : Covers policyBoth1000k26 26 27 :=
  ChainAt.cons partBoth1000k26_26_0 (ChainAt.cons partBoth1000k26_26_1 (ChainAt.cons partBoth1000k26_26_2 (ChainAt.cons partBoth1000k26_26_3 (ChainAt.cons partBoth1000k26_26_4 (ChainAt.cons partBoth1000k26_26_5 (ChainAt.cons partBoth1000k26_26_6 (ChainAt.cons partBoth1000k26_26_7 (ChainAt.cons partBoth1000k26_26_8 (ChainAt.cons partBoth1000k26_26_9 (ChainAt.cons partBoth1000k26_26_10 (ChainAt.cons partBoth1000k26_26_11 (ChainAt.endAt partBoth1000k26_26_12))))))))))))

theorem tableBoth1000k26 : Table policyBoth1000k26 26 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k26_26⟩

end Conjectures.Erdos272.ShortBound.HitCheck

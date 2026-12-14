module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1422 through 1499 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1422k26 : Mid.Policy := ⟨1422, 1499, 0, 0, 12682, 96022, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1422k26 : WorstPoint.checkGains 26 65293 1422 78 = true := by decide +kernel

private theorem partBoth1422k26_26_0 : entry policyBoth1422k26 26 26 254000 192119 2 1 = true := by decide +kernel

private theorem partBoth1422k26_26_1 : entry policyBoth1422k26 26 26 192119 136694 3 1 = true := by decide +kernel

private theorem partBoth1422k26_26_2 : entry policyBoth1422k26 26 26 136694 106419 4 1 = true := by decide +kernel

private theorem partBoth1422k26_26_3 : entry policyBoth1422k26 26 26 106419 78031 5 1 = true := by decide +kernel

private theorem partBoth1422k26_26_4 : entry policyBoth1422k26 26 26 78031 62789 6 1 = true := by decide +kernel

private theorem partBoth1422k26_26_5 : entry policyBoth1422k26 26 26 62789 55214 6 1 = true := by decide +kernel

private theorem partBoth1422k26_26_6 : entry policyBoth1422k26 26 26 55214 48660 5 0 = true := by decide +kernel

private theorem partBoth1422k26_26_7 : entry policyBoth1422k26 26 26 48660 38827 5 0 = true := by decide +kernel

private theorem partBoth1422k26_26_8 : entry policyBoth1422k26 26 26 38827 23250 5 0 = true := by decide +kernel

private theorem partBoth1422k26_26_9 : entry policyBoth1422k26 26 26 23250 6110 3 0 = true := by decide +kernel

private theorem partBoth1422k26_26_10 : entry policyBoth1422k26 26 26 6110 4059 1 1 = true := by decide +kernel

private theorem partBoth1422k26_26_11 : entry policyBoth1422k26 26 26 4059 0 1 1 = true := by decide +kernel

theorem cBoth1422k26_26 : Covers policyBoth1422k26 26 26 :=
  ChainAt.cons partBoth1422k26_26_0 (ChainAt.cons partBoth1422k26_26_1 (ChainAt.cons partBoth1422k26_26_2 (ChainAt.cons partBoth1422k26_26_3 (ChainAt.cons partBoth1422k26_26_4 (ChainAt.cons partBoth1422k26_26_5 (ChainAt.cons partBoth1422k26_26_6 (ChainAt.cons partBoth1422k26_26_7 (ChainAt.cons partBoth1422k26_26_8 (ChainAt.cons partBoth1422k26_26_9 (ChainAt.cons partBoth1422k26_26_10 (ChainAt.endAt partBoth1422k26_26_11)))))))))))

theorem tableBoth1422k26 : Table policyBoth1422k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1422k26_26⟩

end Conjectures.Erdos272.ShortBound.Reach

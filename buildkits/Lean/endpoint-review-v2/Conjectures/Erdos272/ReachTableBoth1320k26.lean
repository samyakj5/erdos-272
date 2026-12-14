module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1421 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k26 : Mid.Policy := ⟨1320, 1421, 0, 0, 13488, 96243, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k26 : WorstPoint.checkGains 26 63425 1320 102 = true := by decide +kernel

private theorem partBoth1320k26_26_0 : entry policyBoth1320k26 26 26 254000 151742 3 1 = true := by decide +kernel

private theorem partBoth1320k26_26_1 : entry policyBoth1320k26 26 26 151742 120626 4 1 = true := by decide +kernel

private theorem partBoth1320k26_26_2 : entry policyBoth1320k26 26 26 120626 96717 5 1 = true := by decide +kernel

private theorem partBoth1320k26_26_3 : entry policyBoth1320k26 26 26 96717 80836 6 1 = true := by decide +kernel

private theorem partBoth1320k26_26_4 : entry policyBoth1320k26 26 26 80836 73830 6 1 = true := by decide +kernel

private theorem partBoth1320k26_26_5 : entry policyBoth1320k26 26 26 73830 70574 6 1 = true := by decide +kernel

private theorem partBoth1320k26_26_6 : entry policyBoth1320k26 26 26 70574 68812 6 1 = true := by decide +kernel

private theorem partBoth1320k26_26_7 : entry policyBoth1320k26 26 26 68812 67066 6 0 = true := by decide +kernel

private theorem partBoth1320k26_26_8 : entry policyBoth1320k26 26 26 67066 64505 6 0 = true := by decide +kernel

private theorem partBoth1320k26_26_9 : entry policyBoth1320k26 26 26 64505 61192 6 0 = true := by decide +kernel

private theorem partBoth1320k26_26_10 : entry policyBoth1320k26 26 26 61192 57167 5 0 = true := by decide +kernel

private theorem partBoth1320k26_26_11 : entry policyBoth1320k26 26 26 57167 51521 5 0 = true := by decide +kernel

private theorem partBoth1320k26_26_12 : entry policyBoth1320k26 26 26 51521 43124 5 0 = true := by decide +kernel

private theorem partBoth1320k26_26_13 : entry policyBoth1320k26 26 26 43124 30087 5 0 = true := by decide +kernel

private theorem partBoth1320k26_26_14 : entry policyBoth1320k26 26 26 30087 11336 4 0 = true := by decide +kernel

private theorem partBoth1320k26_26_15 : entry policyBoth1320k26 26 26 11336 0 2 0 = true := by decide +kernel

theorem cBoth1320k26_26 : Covers policyBoth1320k26 26 26 :=
  ChainAt.cons partBoth1320k26_26_0 (ChainAt.cons partBoth1320k26_26_1 (ChainAt.cons partBoth1320k26_26_2 (ChainAt.cons partBoth1320k26_26_3 (ChainAt.cons partBoth1320k26_26_4 (ChainAt.cons partBoth1320k26_26_5 (ChainAt.cons partBoth1320k26_26_6 (ChainAt.cons partBoth1320k26_26_7 (ChainAt.cons partBoth1320k26_26_8 (ChainAt.cons partBoth1320k26_26_9 (ChainAt.cons partBoth1320k26_26_10 (ChainAt.cons partBoth1320k26_26_11 (ChainAt.cons partBoth1320k26_26_12 (ChainAt.cons partBoth1320k26_26_13 (ChainAt.cons partBoth1320k26_26_14 (ChainAt.endAt partBoth1320k26_26_15)))))))))))))))

theorem tableBoth1320k26 : Table policyBoth1320k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k26_26⟩

end Conjectures.Erdos272.ShortBound.Reach

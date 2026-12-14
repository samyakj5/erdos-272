module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1279 with witness sizes from 26 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k26 : Mid.Policy := ⟨1200, 1279, 7, 5, 14463, 96935, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k26 : WorstPoint.checkGains 26 61146 1200 80 = true := by decide +kernel

private theorem partBoth1200k26_26_0 : entry policyBoth1200k26 26 27 254000 175057 3 1 = true := by decide +kernel

private theorem partBoth1200k26_26_1 : entry policyBoth1200k26 26 27 175057 124293 5 1 = true := by decide +kernel

private theorem partBoth1200k26_26_2 : entry policyBoth1200k26 26 27 124293 105721 6 1 = true := by decide +kernel

private theorem partBoth1200k26_26_3 : entry policyBoth1200k26 26 27 105721 92505 6 1 = true := by decide +kernel

private theorem partBoth1200k26_26_4 : entry policyBoth1200k26 26 27 92505 86715 6 1 = true := by decide +kernel

private theorem partBoth1200k26_26_5 : entry policyBoth1200k26 26 27 86715 82617 6 0 = true := by decide +kernel

private theorem partBoth1200k26_26_6 : entry policyBoth1200k26 26 27 82617 77661 6 0 = true := by decide +kernel

private theorem partBoth1200k26_26_7 : entry policyBoth1200k26 26 27 77661 72544 5 0 = true := by decide +kernel

private theorem partBoth1200k26_26_8 : entry policyBoth1200k26 26 27 72544 65742 5 0 = true := by decide +kernel

private theorem partBoth1200k26_26_9 : entry policyBoth1200k26 26 27 65742 56635 5 0 = true := by decide +kernel

private theorem partBoth1200k26_26_10 : entry policyBoth1200k26 26 27 56635 44014 5 0 = true := by decide +kernel

private theorem partBoth1200k26_26_11 : entry policyBoth1200k26 26 27 44014 29378 4 0 = true := by decide +kernel

private theorem partBoth1200k26_26_12 : entry policyBoth1200k26 26 27 29378 13317 3 0 = true := by decide +kernel

private theorem partBoth1200k26_26_13 : entry policyBoth1200k26 26 27 13317 0 2 0 = true := by decide +kernel

theorem cBoth1200k26_26 : Covers policyBoth1200k26 26 27 :=
  ChainAt.cons partBoth1200k26_26_0 (ChainAt.cons partBoth1200k26_26_1 (ChainAt.cons partBoth1200k26_26_2 (ChainAt.cons partBoth1200k26_26_3 (ChainAt.cons partBoth1200k26_26_4 (ChainAt.cons partBoth1200k26_26_5 (ChainAt.cons partBoth1200k26_26_6 (ChainAt.cons partBoth1200k26_26_7 (ChainAt.cons partBoth1200k26_26_8 (ChainAt.cons partBoth1200k26_26_9 (ChainAt.cons partBoth1200k26_26_10 (ChainAt.cons partBoth1200k26_26_11 (ChainAt.cons partBoth1200k26_26_12 (ChainAt.endAt partBoth1200k26_26_13)))))))))))))

theorem tableBoth1200k26 : Table policyBoth1200k26 26 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k26_26⟩

end Conjectures.Erdos272.ShortBound.Slope

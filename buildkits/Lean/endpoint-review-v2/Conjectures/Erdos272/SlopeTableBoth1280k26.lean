module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1280 through 1319 with witness sizes from 26 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1280k26 : Mid.Policy := ⟨1280, 1319, 7, 5, 13657, 96975, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1280k26 : WorstPoint.checkGains 26 63106 1280 40 = true := by decide +kernel

private theorem partBoth1280k26_26_0 : entry policyBoth1280k26 26 27 254000 162359 3 1 = true := by decide +kernel

private theorem partBoth1280k26_26_1 : entry policyBoth1280k26 26 27 162359 123278 4 1 = true := by decide +kernel

private theorem partBoth1280k26_26_2 : entry policyBoth1280k26 26 27 123278 97758 5 1 = true := by decide +kernel

private theorem partBoth1280k26_26_3 : entry policyBoth1280k26 26 27 97758 78511 6 1 = true := by decide +kernel

private theorem partBoth1280k26_26_4 : entry policyBoth1280k26 26 27 78511 71836 5 0 = true := by decide +kernel

private theorem partBoth1280k26_26_5 : entry policyBoth1280k26 26 27 71836 63055 5 0 = true := by decide +kernel

private theorem partBoth1280k26_26_6 : entry policyBoth1280k26 26 27 63055 51138 5 0 = true := by decide +kernel

private theorem partBoth1280k26_26_7 : entry policyBoth1280k26 26 27 51138 34423 5 0 = true := by decide +kernel

private theorem partBoth1280k26_26_8 : entry policyBoth1280k26 26 27 34423 12320 4 0 = true := by decide +kernel

private theorem partBoth1280k26_26_9 : entry policyBoth1280k26 26 27 12320 0 2 0 = true := by decide +kernel

theorem cBoth1280k26_26 : Covers policyBoth1280k26 26 27 :=
  ChainAt.cons partBoth1280k26_26_0 (ChainAt.cons partBoth1280k26_26_1 (ChainAt.cons partBoth1280k26_26_2 (ChainAt.cons partBoth1280k26_26_3 (ChainAt.cons partBoth1280k26_26_4 (ChainAt.cons partBoth1280k26_26_5 (ChainAt.cons partBoth1280k26_26_6 (ChainAt.cons partBoth1280k26_26_7 (ChainAt.cons partBoth1280k26_26_8 (ChainAt.endAt partBoth1280k26_26_9)))))))))

theorem tableBoth1280k26 : Table policyBoth1280k26 26 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1280k26_26⟩

end Conjectures.Erdos272.ShortBound.Slope

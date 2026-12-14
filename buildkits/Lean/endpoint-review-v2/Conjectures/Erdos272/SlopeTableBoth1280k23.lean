module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1280 through 1319 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1280k23 : Mid.Policy := ⟨1280, 1319, 7, 5, 13657, 95867, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1280k23 : WorstPoint.checkGains 23 57261 1280 40 = true := by decide +kernel

private theorem partBoth1280k23_23_0 : entry policyBoth1280k23 23 23 254000 160918 2 1 = true := by decide +kernel

private theorem partBoth1280k23_23_1 : entry policyBoth1280k23 23 23 160918 111350 3 1 = true := by decide +kernel

private theorem partBoth1280k23_23_2 : entry policyBoth1280k23 23 23 111350 77456 4 1 = true := by decide +kernel

private theorem partBoth1280k23_23_3 : entry policyBoth1280k23 23 23 77456 55307 5 1 = true := by decide +kernel

private theorem partBoth1280k23_23_4 : entry policyBoth1280k23 23 23 55307 44125 5 1 = true := by decide +kernel

private theorem partBoth1280k23_23_5 : entry policyBoth1280k23 23 23 44125 37689 5 1 = true := by decide +kernel

private theorem partBoth1280k23_23_6 : entry policyBoth1280k23 23 23 37689 33808 5 1 = true := by decide +kernel

private theorem partBoth1280k23_23_7 : entry policyBoth1280k23 23 23 33808 28208 5 0 = true := by decide +kernel

private theorem partBoth1280k23_23_8 : entry policyBoth1280k23 23 23 28208 19305 4 0 = true := by decide +kernel

private theorem partBoth1280k23_23_9 : entry policyBoth1280k23 23 23 19305 5492 3 0 = true := by decide +kernel

private theorem partBoth1280k23_23_10 : entry policyBoth1280k23 23 23 5492 0 2 0 = true := by decide +kernel

theorem cBoth1280k23_23 : Covers policyBoth1280k23 23 23 :=
  ChainAt.cons partBoth1280k23_23_0 (ChainAt.cons partBoth1280k23_23_1 (ChainAt.cons partBoth1280k23_23_2 (ChainAt.cons partBoth1280k23_23_3 (ChainAt.cons partBoth1280k23_23_4 (ChainAt.cons partBoth1280k23_23_5 (ChainAt.cons partBoth1280k23_23_6 (ChainAt.cons partBoth1280k23_23_7 (ChainAt.cons partBoth1280k23_23_8 (ChainAt.cons partBoth1280k23_23_9 (ChainAt.endAt partBoth1280k23_23_10))))))))))

theorem tableBoth1280k23 : Table policyBoth1280k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1280k23_23⟩

end Conjectures.Erdos272.ShortBound.Slope

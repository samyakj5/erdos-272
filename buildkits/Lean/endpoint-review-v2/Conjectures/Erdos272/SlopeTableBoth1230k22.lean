module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1230 through 1290 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1230k22 : Mid.Policy := ⟨1230, 1290, 7, 5, 14135, 95508, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1230k22 : WorstPoint.checkGains 22 54262 1230 61 = true := by decide +kernel

private theorem partBoth1230k22_22_0 : entry policyBoth1230k22 22 22 254000 153267 2 1 = true := by decide +kernel

private theorem partBoth1230k22_22_1 : entry policyBoth1230k22 22 22 153267 109639 3 1 = true := by decide +kernel

private theorem partBoth1230k22_22_2 : entry policyBoth1230k22 22 22 109639 74653 4 1 = true := by decide +kernel

private theorem partBoth1230k22_22_3 : entry policyBoth1230k22 22 22 74653 60601 4 1 = true := by decide +kernel

private theorem partBoth1230k22_22_4 : entry policyBoth1230k22 22 22 60601 48761 5 1 = true := by decide +kernel

private theorem partBoth1230k22_22_5 : entry policyBoth1230k22 22 22 48761 41769 5 1 = true := by decide +kernel

private theorem partBoth1230k22_22_6 : entry policyBoth1230k22 22 22 41769 37263 5 1 = true := by decide +kernel

private theorem partBoth1230k22_22_7 : entry policyBoth1230k22 22 22 37263 34343 5 1 = true := by decide +kernel

private theorem partBoth1230k22_22_8 : entry policyBoth1230k22 22 22 34343 32465 5 1 = true := by decide +kernel

private theorem partBoth1230k22_22_9 : entry policyBoth1230k22 22 22 32465 31026 5 1 = true := by decide +kernel

private theorem partBoth1230k22_22_10 : entry policyBoth1230k22 22 22 31026 30105 5 1 = true := by decide +kernel

private theorem partBoth1230k22_22_11 : entry policyBoth1230k22 22 22 30105 29558 5 1 = true := by decide +kernel

private theorem partBoth1230k22_22_12 : entry policyBoth1230k22 22 22 29558 28914 5 0 = true := by decide +kernel

private theorem partBoth1230k22_22_13 : entry policyBoth1230k22 22 22 28914 27340 5 0 = true := by decide +kernel

private theorem partBoth1230k22_22_14 : entry policyBoth1230k22 22 22 27340 23905 5 0 = true := by decide +kernel

private theorem partBoth1230k22_22_15 : entry policyBoth1230k22 22 22 23905 16634 4 0 = true := by decide +kernel

private theorem partBoth1230k22_22_16 : entry policyBoth1230k22 22 22 16634 3543 3 0 = true := by decide +kernel

private theorem partBoth1230k22_22_17 : entry policyBoth1230k22 22 22 3543 0 1 1 = true := by decide +kernel

theorem cBoth1230k22_22 : Covers policyBoth1230k22 22 22 :=
  ChainAt.cons partBoth1230k22_22_0 (ChainAt.cons partBoth1230k22_22_1 (ChainAt.cons partBoth1230k22_22_2 (ChainAt.cons partBoth1230k22_22_3 (ChainAt.cons partBoth1230k22_22_4 (ChainAt.cons partBoth1230k22_22_5 (ChainAt.cons partBoth1230k22_22_6 (ChainAt.cons partBoth1230k22_22_7 (ChainAt.cons partBoth1230k22_22_8 (ChainAt.cons partBoth1230k22_22_9 (ChainAt.cons partBoth1230k22_22_10 (ChainAt.cons partBoth1230k22_22_11 (ChainAt.cons partBoth1230k22_22_12 (ChainAt.cons partBoth1230k22_22_13 (ChainAt.cons partBoth1230k22_22_14 (ChainAt.cons partBoth1230k22_22_15 (ChainAt.cons partBoth1230k22_22_16 (ChainAt.endAt partBoth1230k22_22_17)))))))))))))))))

theorem tableBoth1230k22 : Table policyBoth1230k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1230k22_22⟩

end Conjectures.Erdos272.ShortBound.Slope

module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1249 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k21 : Mid.Policy := ⟨1200, 1249, 7, 5, 14379, 95239, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k21 : WorstPoint.checkGains 21 51360 1200 50 = true := by decide +kernel

private theorem partBoth1200k21_21_0 : entry policyBoth1200k21 21 21 254000 144304 2 1 = true := by decide +kernel

private theorem partBoth1200k21_21_1 : entry policyBoth1200k21 21 21 144304 103840 3 1 = true := by decide +kernel

private theorem partBoth1200k21_21_2 : entry policyBoth1200k21 21 21 103840 82133 3 1 = true := by decide +kernel

private theorem partBoth1200k21_21_3 : entry policyBoth1200k21 21 21 82133 61253 4 1 = true := by decide +kernel

private theorem partBoth1200k21_21_4 : entry policyBoth1200k21 21 21 61253 51471 4 1 = true := by decide +kernel

private theorem partBoth1200k21_21_5 : entry policyBoth1200k21 21 21 51471 42924 5 1 = true := by decide +kernel

private theorem partBoth1200k21_21_6 : entry policyBoth1200k21 21 21 42924 37329 5 1 = true := by decide +kernel

private theorem partBoth1200k21_21_7 : entry policyBoth1200k21 21 21 37329 33288 5 1 = true := by decide +kernel

private theorem partBoth1200k21_21_8 : entry policyBoth1200k21 21 21 33288 30497 5 1 = true := by decide +kernel

private theorem partBoth1200k21_21_9 : entry policyBoth1200k21 21 21 30497 28329 5 1 = true := by decide +kernel

private theorem partBoth1200k21_21_10 : entry policyBoth1200k21 21 21 28329 26888 5 1 = true := by decide +kernel

private theorem partBoth1200k21_21_11 : entry policyBoth1200k21 21 21 26888 25204 5 1 = true := by decide +kernel

private theorem partBoth1200k21_21_12 : entry policyBoth1200k21 21 21 25204 24056 5 1 = true := by decide +kernel

private theorem partBoth1200k21_21_13 : entry policyBoth1200k21 21 21 24056 22966 5 1 = true := by decide +kernel

private theorem partBoth1200k21_21_14 : entry policyBoth1200k21 21 21 22966 20565 4 0 = true := by decide +kernel

private theorem partBoth1200k21_21_15 : entry policyBoth1200k21 21 21 20565 14366 4 0 = true := by decide +kernel

private theorem partBoth1200k21_21_16 : entry policyBoth1200k21 21 21 14366 1587 3 0 = true := by decide +kernel

private theorem partBoth1200k21_21_17 : entry policyBoth1200k21 21 21 1587 0 1 1 = true := by decide +kernel

theorem cBoth1200k21_21 : Covers policyBoth1200k21 21 21 :=
  ChainAt.cons partBoth1200k21_21_0 (ChainAt.cons partBoth1200k21_21_1 (ChainAt.cons partBoth1200k21_21_2 (ChainAt.cons partBoth1200k21_21_3 (ChainAt.cons partBoth1200k21_21_4 (ChainAt.cons partBoth1200k21_21_5 (ChainAt.cons partBoth1200k21_21_6 (ChainAt.cons partBoth1200k21_21_7 (ChainAt.cons partBoth1200k21_21_8 (ChainAt.cons partBoth1200k21_21_9 (ChainAt.cons partBoth1200k21_21_10 (ChainAt.cons partBoth1200k21_21_11 (ChainAt.cons partBoth1200k21_21_12 (ChainAt.cons partBoth1200k21_21_13 (ChainAt.cons partBoth1200k21_21_14 (ChainAt.cons partBoth1200k21_21_15 (ChainAt.cons partBoth1200k21_21_16 (ChainAt.endAt partBoth1200k21_21_17)))))))))))))))))

theorem tableBoth1200k21 : Table policyBoth1200k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k21_21⟩

end Conjectures.Erdos272.ShortBound.Slope

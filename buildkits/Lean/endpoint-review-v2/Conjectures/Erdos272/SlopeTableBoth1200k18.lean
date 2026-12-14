module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1319 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k18 : Mid.Policy := ⟨1200, 1319, 7, 5, 14567, 93450, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k18 : WorstPoint.checkGains 18 44507 1200 120 = true := by decide +kernel

private theorem partBoth1200k18_18_0 : entry policyBoth1200k18 18 18 254000 168217 1 1 = true := by decide +kernel

private theorem partBoth1200k18_18_1 : entry policyBoth1200k18 18 18 168217 105196 2 1 = true := by decide +kernel

private theorem partBoth1200k18_18_2 : entry policyBoth1200k18 18 18 105196 84121 2 1 = true := by decide +kernel

private theorem partBoth1200k18_18_3 : entry policyBoth1200k18 18 18 84121 58952 3 1 = true := by decide +kernel

private theorem partBoth1200k18_18_4 : entry policyBoth1200k18 18 18 58952 47607 3 1 = true := by decide +kernel

private theorem partBoth1200k18_18_5 : entry policyBoth1200k18 18 18 47607 37197 4 1 = true := by decide +kernel

private theorem partBoth1200k18_18_6 : entry policyBoth1200k18 18 18 37197 29479 4 1 = true := by decide +kernel

private theorem partBoth1200k18_18_7 : entry policyBoth1200k18 18 18 29479 23537 4 1 = true := by decide +kernel

private theorem partBoth1200k18_18_8 : entry policyBoth1200k18 18 18 23537 18388 4 1 = true := by decide +kernel

private theorem partBoth1200k18_18_9 : entry policyBoth1200k18 18 18 18388 12794 4 1 = true := by decide +kernel

private theorem partBoth1200k18_18_10 : entry policyBoth1200k18 18 18 12794 6338 4 1 = true := by decide +kernel

private theorem partBoth1200k18_18_11 : entry policyBoth1200k18 18 18 6338 2550 2 0 = true := by decide +kernel

private theorem partBoth1200k18_18_12 : entry policyBoth1200k18 18 18 2550 1216 1 1 = true := by decide +kernel

private theorem partBoth1200k18_18_13 : entry policyBoth1200k18 18 18 1216 0 1 1 = true := by decide +kernel

theorem cBoth1200k18_18 : Covers policyBoth1200k18 18 18 :=
  ChainAt.cons partBoth1200k18_18_0 (ChainAt.cons partBoth1200k18_18_1 (ChainAt.cons partBoth1200k18_18_2 (ChainAt.cons partBoth1200k18_18_3 (ChainAt.cons partBoth1200k18_18_4 (ChainAt.cons partBoth1200k18_18_5 (ChainAt.cons partBoth1200k18_18_6 (ChainAt.cons partBoth1200k18_18_7 (ChainAt.cons partBoth1200k18_18_8 (ChainAt.cons partBoth1200k18_18_9 (ChainAt.cons partBoth1200k18_18_10 (ChainAt.cons partBoth1200k18_18_11 (ChainAt.cons partBoth1200k18_18_12 (ChainAt.endAt partBoth1200k18_18_13)))))))))))))

theorem tableBoth1200k18 : Table policyBoth1200k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k18_18⟩

end Conjectures.Erdos272.ShortBound.Slope

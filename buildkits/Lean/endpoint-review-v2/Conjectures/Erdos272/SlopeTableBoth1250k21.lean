module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1250 through 1319 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1250k21 : Mid.Policy := ⟨1250, 1319, 7, 5, 13985, 94887, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1250k21 : WorstPoint.checkGains 21 52092 1250 70 = true := by decide +kernel

private theorem partBoth1250k21_21_0 : entry policyBoth1250k21 21 21 254000 137506 2 1 = true := by decide +kernel

private theorem partBoth1250k21_21_1 : entry policyBoth1250k21 21 21 137506 99661 3 1 = true := by decide +kernel

private theorem partBoth1250k21_21_2 : entry policyBoth1250k21 21 21 99661 76875 3 1 = true := by decide +kernel

private theorem partBoth1250k21_21_3 : entry policyBoth1250k21 21 21 76875 56158 4 1 = true := by decide +kernel

private theorem partBoth1250k21_21_4 : entry policyBoth1250k21 21 21 56158 46013 4 1 = true := by decide +kernel

private theorem partBoth1250k21_21_5 : entry policyBoth1250k21 21 21 46013 36891 5 1 = true := by decide +kernel

private theorem partBoth1250k21_21_6 : entry policyBoth1250k21 21 21 36891 30599 5 1 = true := by decide +kernel

private theorem partBoth1250k21_21_7 : entry policyBoth1250k21 21 21 30599 25877 5 1 = true := by decide +kernel

private theorem partBoth1250k21_21_8 : entry policyBoth1250k21 21 21 25877 22361 5 1 = true := by decide +kernel

private theorem partBoth1250k21_21_9 : entry policyBoth1250k21 21 21 22361 19002 5 1 = true := by decide +kernel

private theorem partBoth1250k21_21_10 : entry policyBoth1250k21 21 21 19002 12477 4 0 = true := by decide +kernel

private theorem partBoth1250k21_21_11 : entry policyBoth1250k21 21 21 12477 0 3 0 = true := by decide +kernel

theorem cBoth1250k21_21 : Covers policyBoth1250k21 21 21 :=
  ChainAt.cons partBoth1250k21_21_0 (ChainAt.cons partBoth1250k21_21_1 (ChainAt.cons partBoth1250k21_21_2 (ChainAt.cons partBoth1250k21_21_3 (ChainAt.cons partBoth1250k21_21_4 (ChainAt.cons partBoth1250k21_21_5 (ChainAt.cons partBoth1250k21_21_6 (ChainAt.cons partBoth1250k21_21_7 (ChainAt.cons partBoth1250k21_21_8 (ChainAt.cons partBoth1250k21_21_9 (ChainAt.cons partBoth1250k21_21_10 (ChainAt.endAt partBoth1250k21_21_11)))))))))))

theorem tableBoth1250k21 : Table policyBoth1250k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1250k21_21⟩

end Conjectures.Erdos272.ShortBound.Slope

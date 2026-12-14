module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1141 through 1166 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1141k21 : Mid.Policy := ⟨1141, 1166, 7, 5, 9077, 95863, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1141k21 : WorstPoint.checkGains 21 51204 1141 26 = true := by decide +kernel

private theorem partBoth1141k21_21_0 : entry policyBoth1141k21 21 21 254000 153130 2 1 = true := by decide +kernel

private theorem partBoth1141k21_21_1 : entry policyBoth1141k21 21 21 153130 109939 3 1 = true := by decide +kernel

private theorem partBoth1141k21_21_2 : entry policyBoth1141k21 21 21 109939 76586 4 1 = true := by decide +kernel

private theorem partBoth1141k21_21_3 : entry policyBoth1141k21 21 21 76586 62700 4 1 = true := by decide +kernel

private theorem partBoth1141k21_21_4 : entry policyBoth1141k21 21 21 62700 52802 5 1 = true := by decide +kernel

private theorem partBoth1141k21_21_5 : entry policyBoth1141k21 21 21 52802 46724 5 1 = true := by decide +kernel

private theorem partBoth1141k21_21_6 : entry policyBoth1141k21 21 21 46724 42724 5 1 = true := by decide +kernel

private theorem partBoth1141k21_21_7 : entry policyBoth1141k21 21 21 42724 40020 5 1 = true := by decide +kernel

private theorem partBoth1141k21_21_8 : entry policyBoth1141k21 21 21 40020 38141 5 1 = true := by decide +kernel

private theorem partBoth1141k21_21_9 : entry policyBoth1141k21 21 21 38141 36878 5 1 = true := by decide +kernel

private theorem partBoth1141k21_21_10 : entry policyBoth1141k21 21 21 36878 35877 5 1 = true := by decide +kernel

private theorem partBoth1141k21_21_11 : entry policyBoth1141k21 21 21 35877 35121 5 0 = true := by decide +kernel

private theorem partBoth1141k21_21_12 : entry policyBoth1141k21 21 21 35121 33675 5 0 = true := by decide +kernel

private theorem partBoth1141k21_21_13 : entry policyBoth1141k21 21 21 33675 30746 5 0 = true := by decide +kernel

private theorem partBoth1141k21_21_14 : entry policyBoth1141k21 21 21 30746 26252 4 0 = true := by decide +kernel

private theorem partBoth1141k21_21_15 : entry policyBoth1141k21 21 21 26252 15905 4 0 = true := by decide +kernel

private theorem partBoth1141k21_21_16 : entry policyBoth1141k21 21 21 15905 0 3 0 = true := by decide +kernel

theorem cBoth1141k21_21 : Covers policyBoth1141k21 21 21 :=
  ChainAt.cons partBoth1141k21_21_0 (ChainAt.cons partBoth1141k21_21_1 (ChainAt.cons partBoth1141k21_21_2 (ChainAt.cons partBoth1141k21_21_3 (ChainAt.cons partBoth1141k21_21_4 (ChainAt.cons partBoth1141k21_21_5 (ChainAt.cons partBoth1141k21_21_6 (ChainAt.cons partBoth1141k21_21_7 (ChainAt.cons partBoth1141k21_21_8 (ChainAt.cons partBoth1141k21_21_9 (ChainAt.cons partBoth1141k21_21_10 (ChainAt.cons partBoth1141k21_21_11 (ChainAt.cons partBoth1141k21_21_12 (ChainAt.cons partBoth1141k21_21_13 (ChainAt.cons partBoth1141k21_21_14 (ChainAt.cons partBoth1141k21_21_15 (ChainAt.endAt partBoth1141k21_21_16))))))))))))))))

theorem tableBoth1141k21 : Table policyBoth1141k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1141k21_21⟩

end Conjectures.Erdos272.ShortBound.Ascent

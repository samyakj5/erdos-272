module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1040 through 1099 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1040k23 : Mid.Policy := ⟨1040, 1099, 8, 5, 7284, 97024, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1040k23 : WorstPoint.checkGains 23 53665 1040 60 = true := by decide +kernel

private theorem partBoth1040k23_23_0 : entry policyBoth1040k23 23 23 254000 155358 3 1 = true := by decide +kernel

private theorem partBoth1040k23_23_1 : entry policyBoth1040k23 23 23 155358 125251 4 1 = true := by decide +kernel

private theorem partBoth1040k23_23_2 : entry policyBoth1040k23 23 23 125251 114792 5 1 = true := by decide +kernel

private theorem partBoth1040k23_23_3 : entry policyBoth1040k23 23 23 114792 99770 5 1 = true := by decide +kernel

private theorem partBoth1040k23_23_4 : entry policyBoth1040k23 23 23 99770 85374 5 999 = true := by decide +kernel

private theorem partBoth1040k23_23_5 : entry policyBoth1040k23 23 23 85374 78779 5 999 = true := by decide +kernel

private theorem partBoth1040k23_23_6 : entry policyBoth1040k23 23 23 78779 73579 6 999 = true := by decide +kernel

private theorem partBoth1040k23_23_7 : entry policyBoth1040k23 23 23 73579 70537 6 999 = true := by decide +kernel

private theorem partBoth1040k23_23_8 : entry policyBoth1040k23 23 23 70537 68723 6 999 = true := by decide +kernel

private theorem partBoth1040k23_23_9 : entry policyBoth1040k23 23 23 68723 66583 5 0 = true := by decide +kernel

private theorem partBoth1040k23_23_10 : entry policyBoth1040k23 23 23 66583 63451 5 0 = true := by decide +kernel

private theorem partBoth1040k23_23_11 : entry policyBoth1040k23 23 23 63451 58781 5 0 = true := by decide +kernel

private theorem partBoth1040k23_23_12 : entry policyBoth1040k23 23 23 58781 51710 5 0 = true := by decide +kernel

private theorem partBoth1040k23_23_13 : entry policyBoth1040k23 23 23 51710 40830 5 0 = true := by decide +kernel

private theorem partBoth1040k23_23_14 : entry policyBoth1040k23 23 23 40830 25839 4 0 = true := by decide +kernel

private theorem partBoth1040k23_23_15 : entry policyBoth1040k23 23 23 25839 5513 3 0 = true := by decide +kernel

private theorem partBoth1040k23_23_16 : entry policyBoth1040k23 23 23 5513 0 1 1 = true := by decide +kernel

theorem cBoth1040k23_23 : Covers policyBoth1040k23 23 23 :=
  ChainAt.cons partBoth1040k23_23_0 (ChainAt.cons partBoth1040k23_23_1 (ChainAt.cons partBoth1040k23_23_2 (ChainAt.cons partBoth1040k23_23_3 (ChainAt.cons partBoth1040k23_23_4 (ChainAt.cons partBoth1040k23_23_5 (ChainAt.cons partBoth1040k23_23_6 (ChainAt.cons partBoth1040k23_23_7 (ChainAt.cons partBoth1040k23_23_8 (ChainAt.cons partBoth1040k23_23_9 (ChainAt.cons partBoth1040k23_23_10 (ChainAt.cons partBoth1040k23_23_11 (ChainAt.cons partBoth1040k23_23_12 (ChainAt.cons partBoth1040k23_23_13 (ChainAt.cons partBoth1040k23_23_14 (ChainAt.cons partBoth1040k23_23_15 (ChainAt.endAt partBoth1040k23_23_16))))))))))))))))

theorem tableBoth1040k23 : Table policyBoth1040k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1040k23_23⟩

end Conjectures.Erdos272.ShortBound.HitCheck

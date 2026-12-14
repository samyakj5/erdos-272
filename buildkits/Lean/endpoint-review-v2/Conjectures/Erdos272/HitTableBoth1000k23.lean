module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1039 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k23 : Mid.Policy := ⟨1000, 1039, 8, 5, 7523, 97483, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k23 : WorstPoint.checkGains 23 52924 1000 40 = true := by decide +kernel

private theorem partBoth1000k23_23_0 : entry policyBoth1000k23 23 23 254000 161801 3 1 = true := by decide +kernel

private theorem partBoth1000k23_23_1 : entry policyBoth1000k23 23 23 161801 130143 4 1 = true := by decide +kernel

private theorem partBoth1000k23_23_2 : entry policyBoth1000k23 23 23 130143 118656 5 1 = true := by decide +kernel

private theorem partBoth1000k23_23_3 : entry policyBoth1000k23 23 23 118656 105508 5 1 = true := by decide +kernel

private theorem partBoth1000k23_23_4 : entry policyBoth1000k23 23 23 105508 91864 5 999 = true := by decide +kernel

private theorem partBoth1000k23_23_5 : entry policyBoth1000k23 23 23 91864 85750 5 999 = true := by decide +kernel

private theorem partBoth1000k23_23_6 : entry policyBoth1000k23 23 23 85750 80872 6 999 = true := by decide +kernel

private theorem partBoth1000k23_23_7 : entry policyBoth1000k23 23 23 80872 78226 6 999 = true := by decide +kernel

private theorem partBoth1000k23_23_8 : entry policyBoth1000k23 23 23 78226 76541 5 0 = true := by decide +kernel

private theorem partBoth1000k23_23_9 : entry policyBoth1000k23 23 23 76541 74220 5 0 = true := by decide +kernel

private theorem partBoth1000k23_23_10 : entry policyBoth1000k23 23 23 74220 70865 5 0 = true := by decide +kernel

private theorem partBoth1000k23_23_11 : entry policyBoth1000k23 23 23 70865 66193 5 0 = true := by decide +kernel

private theorem partBoth1000k23_23_12 : entry policyBoth1000k23 23 23 66193 59533 5 0 = true := by decide +kernel

private theorem partBoth1000k23_23_13 : entry policyBoth1000k23 23 23 59533 49731 5 0 = true := by decide +kernel

private theorem partBoth1000k23_23_14 : entry policyBoth1000k23 23 23 49731 37938 4 0 = true := by decide +kernel

private theorem partBoth1000k23_23_15 : entry policyBoth1000k23 23 23 37938 18014 4 0 = true := by decide +kernel

private theorem partBoth1000k23_23_16 : entry policyBoth1000k23 23 23 18014 2244 2 0 = true := by decide +kernel

private theorem partBoth1000k23_23_17 : entry policyBoth1000k23 23 23 2244 0 1 1 = true := by decide +kernel

theorem cBoth1000k23_23 : Covers policyBoth1000k23 23 23 :=
  ChainAt.cons partBoth1000k23_23_0 (ChainAt.cons partBoth1000k23_23_1 (ChainAt.cons partBoth1000k23_23_2 (ChainAt.cons partBoth1000k23_23_3 (ChainAt.cons partBoth1000k23_23_4 (ChainAt.cons partBoth1000k23_23_5 (ChainAt.cons partBoth1000k23_23_6 (ChainAt.cons partBoth1000k23_23_7 (ChainAt.cons partBoth1000k23_23_8 (ChainAt.cons partBoth1000k23_23_9 (ChainAt.cons partBoth1000k23_23_10 (ChainAt.cons partBoth1000k23_23_11 (ChainAt.cons partBoth1000k23_23_12 (ChainAt.cons partBoth1000k23_23_13 (ChainAt.cons partBoth1000k23_23_14 (ChainAt.cons partBoth1000k23_23_15 (ChainAt.cons partBoth1000k23_23_16 (ChainAt.endAt partBoth1000k23_23_17)))))))))))))))))

theorem tableBoth1000k23 : Table policyBoth1000k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k23_23⟩

end Conjectures.Erdos272.ShortBound.HitCheck

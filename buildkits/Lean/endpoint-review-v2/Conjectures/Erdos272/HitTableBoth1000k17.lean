module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k17 : Mid.Policy := ⟨1000, 1099, 8, 5, 6407, 93985, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k17 : WorstPoint.checkGains 17 40303 1000 100 = true := by decide +kernel

private theorem partBoth1000k17_17_0 : entry policyBoth1000k17 17 17 254000 189015 1 1 = true := by decide +kernel

private theorem partBoth1000k17_17_1 : entry policyBoth1000k17 17 17 189015 125498 2 1 = true := by decide +kernel

private theorem partBoth1000k17_17_2 : entry policyBoth1000k17 17 17 125498 107573 3 1 = true := by decide +kernel

private theorem partBoth1000k17_17_3 : entry policyBoth1000k17 17 17 107573 78232 3 999 = true := by decide +kernel

private theorem partBoth1000k17_17_4 : entry policyBoth1000k17 17 17 78232 65060 3 999 = true := by decide +kernel

private theorem partBoth1000k17_17_5 : entry policyBoth1000k17 17 17 65060 53679 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_6 : entry policyBoth1000k17 17 17 53679 45574 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_7 : entry policyBoth1000k17 17 17 45574 39470 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_8 : entry policyBoth1000k17 17 17 39470 34666 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_9 : entry policyBoth1000k17 17 17 34666 30706 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_10 : entry policyBoth1000k17 17 17 30706 27426 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_11 : entry policyBoth1000k17 17 17 27426 24709 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_12 : entry policyBoth1000k17 17 17 24709 21224 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_13 : entry policyBoth1000k17 17 17 21224 16987 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_14 : entry policyBoth1000k17 17 17 16987 12254 4 999 = true := by decide +kernel

private theorem partBoth1000k17_17_15 : entry policyBoth1000k17 17 17 12254 6148 3 0 = true := by decide +kernel

private theorem partBoth1000k17_17_16 : entry policyBoth1000k17 17 17 6148 0 2 0 = true := by decide +kernel

theorem cBoth1000k17_17 : Covers policyBoth1000k17 17 17 :=
  ChainAt.cons partBoth1000k17_17_0 (ChainAt.cons partBoth1000k17_17_1 (ChainAt.cons partBoth1000k17_17_2 (ChainAt.cons partBoth1000k17_17_3 (ChainAt.cons partBoth1000k17_17_4 (ChainAt.cons partBoth1000k17_17_5 (ChainAt.cons partBoth1000k17_17_6 (ChainAt.cons partBoth1000k17_17_7 (ChainAt.cons partBoth1000k17_17_8 (ChainAt.cons partBoth1000k17_17_9 (ChainAt.cons partBoth1000k17_17_10 (ChainAt.cons partBoth1000k17_17_11 (ChainAt.cons partBoth1000k17_17_12 (ChainAt.cons partBoth1000k17_17_13 (ChainAt.cons partBoth1000k17_17_14 (ChainAt.cons partBoth1000k17_17_15 (ChainAt.endAt partBoth1000k17_17_16))))))))))))))))

theorem tableBoth1000k17 : Table policyBoth1000k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k17_17⟩

end Conjectures.Erdos272.ShortBound.HitCheck

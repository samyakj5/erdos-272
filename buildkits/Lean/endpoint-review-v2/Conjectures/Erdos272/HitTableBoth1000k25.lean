module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1039 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k25 : Mid.Policy := ⟨1000, 1039, 8, 5, 7895, 98309, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k25 : WorstPoint.checkGains 25 56359 1000 40 = true := by decide +kernel

private theorem partBoth1000k25_25_0 : entry policyBoth1000k25 25 25 254000 186378 3 1 = true := by decide +kernel

private theorem partBoth1000k25_25_1 : entry policyBoth1000k25 25 25 186378 150998 4 1 = true := by decide +kernel

private theorem partBoth1000k25_25_2 : entry policyBoth1000k25 25 25 150998 130599 5 1 = true := by decide +kernel

private theorem partBoth1000k25_25_3 : entry policyBoth1000k25 25 25 130599 124674 6 1 = true := by decide +kernel

private theorem partBoth1000k25_25_4 : entry policyBoth1000k25 25 25 124674 116206 6 0 = true := by decide +kernel

private theorem partBoth1000k25_25_5 : entry policyBoth1000k25 25 25 116206 106338 5 0 = true := by decide +kernel

private theorem partBoth1000k25_25_6 : entry policyBoth1000k25 25 25 106338 92143 5 0 = true := by decide +kernel

private theorem partBoth1000k25_25_7 : entry policyBoth1000k25 25 25 92143 75251 5 0 = true := by decide +kernel

private theorem partBoth1000k25_25_8 : entry policyBoth1000k25 25 25 75251 54377 5 0 = true := by decide +kernel

private theorem partBoth1000k25_25_9 : entry policyBoth1000k25 25 25 54377 30955 4 0 = true := by decide +kernel

private theorem partBoth1000k25_25_10 : entry policyBoth1000k25 25 25 30955 2891 3 0 = true := by decide +kernel

private theorem partBoth1000k25_25_11 : entry policyBoth1000k25 25 25 2891 0 1 1 = true := by decide +kernel

theorem cBoth1000k25_25 : Covers policyBoth1000k25 25 25 :=
  ChainAt.cons partBoth1000k25_25_0 (ChainAt.cons partBoth1000k25_25_1 (ChainAt.cons partBoth1000k25_25_2 (ChainAt.cons partBoth1000k25_25_3 (ChainAt.cons partBoth1000k25_25_4 (ChainAt.cons partBoth1000k25_25_5 (ChainAt.cons partBoth1000k25_25_6 (ChainAt.cons partBoth1000k25_25_7 (ChainAt.cons partBoth1000k25_25_8 (ChainAt.cons partBoth1000k25_25_9 (ChainAt.cons partBoth1000k25_25_10 (ChainAt.endAt partBoth1000k25_25_11)))))))))))

theorem tableBoth1000k25 : Table policyBoth1000k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k25_25⟩

end Conjectures.Erdos272.ShortBound.HitCheck

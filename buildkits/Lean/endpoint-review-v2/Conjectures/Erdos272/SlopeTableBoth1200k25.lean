module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1279 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k25 : Mid.Policy := ⟨1200, 1279, 7, 5, 14463, 96587, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k25 : WorstPoint.checkGains 25 59364 1200 80 = true := by decide +kernel

private theorem partBoth1200k25_25_0 : entry policyBoth1200k25 25 25 254000 149839 3 1 = true := by decide +kernel

private theorem partBoth1200k25_25_1 : entry policyBoth1200k25 25 25 149839 117636 4 1 = true := by decide +kernel

private theorem partBoth1200k25_25_2 : entry policyBoth1200k25 25 25 117636 92169 5 1 = true := by decide +kernel

private theorem partBoth1200k25_25_3 : entry policyBoth1200k25 25 25 92169 78274 5 1 = true := by decide +kernel

private theorem partBoth1200k25_25_4 : entry policyBoth1200k25 25 25 78274 69617 6 1 = true := by decide +kernel

private theorem partBoth1200k25_25_5 : entry policyBoth1200k25 25 25 69617 65081 6 1 = true := by decide +kernel

private theorem partBoth1200k25_25_6 : entry policyBoth1200k25 25 25 65081 62455 6 1 = true := by decide +kernel

private theorem partBoth1200k25_25_7 : entry policyBoth1200k25 25 25 62455 60129 5 0 = true := by decide +kernel

private theorem partBoth1200k25_25_8 : entry policyBoth1200k25 25 25 60129 56723 5 0 = true := by decide +kernel

private theorem partBoth1200k25_25_9 : entry policyBoth1200k25 25 25 56723 51713 5 0 = true := by decide +kernel

private theorem partBoth1200k25_25_10 : entry policyBoth1200k25 25 25 51713 44067 5 0 = true := by decide +kernel

private theorem partBoth1200k25_25_11 : entry policyBoth1200k25 25 25 44067 32331 5 0 = true := by decide +kernel

private theorem partBoth1200k25_25_12 : entry policyBoth1200k25 25 25 32331 15396 4 0 = true := by decide +kernel

private theorem partBoth1200k25_25_13 : entry policyBoth1200k25 25 25 15396 1997 2 0 = true := by decide +kernel

private theorem partBoth1200k25_25_14 : entry policyBoth1200k25 25 25 1997 0 1 1 = true := by decide +kernel

theorem cBoth1200k25_25 : Covers policyBoth1200k25 25 25 :=
  ChainAt.cons partBoth1200k25_25_0 (ChainAt.cons partBoth1200k25_25_1 (ChainAt.cons partBoth1200k25_25_2 (ChainAt.cons partBoth1200k25_25_3 (ChainAt.cons partBoth1200k25_25_4 (ChainAt.cons partBoth1200k25_25_5 (ChainAt.cons partBoth1200k25_25_6 (ChainAt.cons partBoth1200k25_25_7 (ChainAt.cons partBoth1200k25_25_8 (ChainAt.cons partBoth1200k25_25_9 (ChainAt.cons partBoth1200k25_25_10 (ChainAt.cons partBoth1200k25_25_11 (ChainAt.cons partBoth1200k25_25_12 (ChainAt.cons partBoth1200k25_25_13 (ChainAt.endAt partBoth1200k25_25_14))))))))))))))

theorem tableBoth1200k25 : Table policyBoth1200k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k25_25⟩

end Conjectures.Erdos272.ShortBound.Slope

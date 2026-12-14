module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1280 through 1319 with witness sizes from 25 to 25. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1280k25 : Mid.Policy := ⟨1280, 1319, 7, 5, 13657, 96621, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1280k25 : WorstPoint.checkGains 25 61240 1280 40 = true := by decide +kernel

private theorem partBoth1280k25_25_0 : entry policyBoth1280k25 25 25 254000 192698 2 1 = true := by decide +kernel

private theorem partBoth1280k25_25_1 : entry policyBoth1280k25 25 25 192698 133657 3 1 = true := by decide +kernel

private theorem partBoth1280k25_25_2 : entry policyBoth1280k25 25 25 133657 103643 4 1 = true := by decide +kernel

private theorem partBoth1280k25_25_3 : entry policyBoth1280k25 25 25 103643 73019 5 1 = true := by decide +kernel

private theorem partBoth1280k25_25_4 : entry policyBoth1280k25 25 25 73019 60530 5 1 = true := by decide +kernel

private theorem partBoth1280k25_25_5 : entry policyBoth1280k25 25 25 60530 51188 6 1 = true := by decide +kernel

private theorem partBoth1280k25_25_6 : entry policyBoth1280k25 25 25 51188 41681 5 0 = true := by decide +kernel

private theorem partBoth1280k25_25_7 : entry policyBoth1280k25 25 25 41681 30923 4 0 = true := by decide +kernel

private theorem partBoth1280k25_25_8 : entry policyBoth1280k25 25 25 30923 11759 4 0 = true := by decide +kernel

private theorem partBoth1280k25_25_9 : entry policyBoth1280k25 25 25 11759 0 2 0 = true := by decide +kernel

theorem cBoth1280k25_25 : Covers policyBoth1280k25 25 25 :=
  ChainAt.cons partBoth1280k25_25_0 (ChainAt.cons partBoth1280k25_25_1 (ChainAt.cons partBoth1280k25_25_2 (ChainAt.cons partBoth1280k25_25_3 (ChainAt.cons partBoth1280k25_25_4 (ChainAt.cons partBoth1280k25_25_5 (ChainAt.cons partBoth1280k25_25_6 (ChainAt.cons partBoth1280k25_25_7 (ChainAt.cons partBoth1280k25_25_8 (ChainAt.endAt partBoth1280k25_25_9)))))))))

theorem tableBoth1280k25 : Table policyBoth1280k25 25 25 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1280k25_25⟩

end Conjectures.Erdos272.ShortBound.Slope

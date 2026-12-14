module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1291 through 1319 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1291k22 : Mid.Policy := ⟨1291, 1319, 7, 5, 13541, 95468, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1291k22 : WorstPoint.checkGains 22 55154 1291 29 = true := by decide +kernel

private theorem partBoth1291k22_22_0 : entry policyBoth1291k22 22 22 254000 144260 2 1 = true := by decide +kernel

private theorem partBoth1291k22_22_1 : entry policyBoth1291k22 22 22 144260 99841 3 1 = true := by decide +kernel

private theorem partBoth1291k22_22_2 : entry policyBoth1291k22 22 22 99841 63849 4 1 = true := by decide +kernel

private theorem partBoth1291k22_22_3 : entry policyBoth1291k22 22 22 63849 49216 4 1 = true := by decide +kernel

private theorem partBoth1291k22_22_4 : entry policyBoth1291k22 22 22 49216 36246 5 1 = true := by decide +kernel

private theorem partBoth1291k22_22_5 : entry policyBoth1291k22 22 22 36246 28137 5 1 = true := by decide +kernel

private theorem partBoth1291k22_22_6 : entry policyBoth1291k22 22 22 28137 22540 5 1 = true := by decide +kernel

private theorem partBoth1291k22_22_7 : entry policyBoth1291k22 22 22 22540 12634 4 0 = true := by decide +kernel

private theorem partBoth1291k22_22_8 : entry policyBoth1291k22 22 22 12634 0 3 0 = true := by decide +kernel

theorem cBoth1291k22_22 : Covers policyBoth1291k22 22 22 :=
  ChainAt.cons partBoth1291k22_22_0 (ChainAt.cons partBoth1291k22_22_1 (ChainAt.cons partBoth1291k22_22_2 (ChainAt.cons partBoth1291k22_22_3 (ChainAt.cons partBoth1291k22_22_4 (ChainAt.cons partBoth1291k22_22_5 (ChainAt.cons partBoth1291k22_22_6 (ChainAt.cons partBoth1291k22_22_7 (ChainAt.endAt partBoth1291k22_22_8))))))))

theorem tableBoth1291k22 : Table policyBoth1291k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1291k22_22⟩

end Conjectures.Erdos272.ShortBound.Slope

module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1250 through 1319 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1250k24 : Mid.Policy := ⟨1250, 1319, 7, 5, 13985, 96076, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1250k24 : WorstPoint.checkGains 24 58361 1250 70 = true := by decide +kernel

private theorem partBoth1250k24_24_0 : entry policyBoth1250k24 24 24 254000 181092 2 1 = true := by decide +kernel

private theorem partBoth1250k24_24_1 : entry policyBoth1250k24 24 24 181092 126508 3 1 = true := by decide +kernel

private theorem partBoth1250k24_24_2 : entry policyBoth1250k24 24 24 126508 101904 4 1 = true := by decide +kernel

private theorem partBoth1250k24_24_3 : entry policyBoth1250k24 24 24 101904 80763 4 1 = true := by decide +kernel

private theorem partBoth1250k24_24_4 : entry policyBoth1250k24 24 24 80763 63879 5 1 = true := by decide +kernel

private theorem partBoth1250k24_24_5 : entry policyBoth1250k24 24 24 63879 55803 5 1 = true := by decide +kernel

private theorem partBoth1250k24_24_6 : entry policyBoth1250k24 24 24 55803 50180 6 1 = true := by decide +kernel

private theorem partBoth1250k24_24_7 : entry policyBoth1250k24 24 24 50180 46540 6 1 = true := by decide +kernel

private theorem partBoth1250k24_24_8 : entry policyBoth1250k24 24 24 46540 44047 5 0 = true := by decide +kernel

private theorem partBoth1250k24_24_9 : entry policyBoth1250k24 24 24 44047 40098 5 0 = true := by decide +kernel

private theorem partBoth1250k24_24_10 : entry policyBoth1250k24 24 24 40098 33381 5 0 = true := by decide +kernel

private theorem partBoth1250k24_24_11 : entry policyBoth1250k24 24 24 33381 24319 4 0 = true := by decide +kernel

private theorem partBoth1250k24_24_12 : entry policyBoth1250k24 24 24 24319 5446 4 0 = true := by decide +kernel

private theorem partBoth1250k24_24_13 : entry policyBoth1250k24 24 24 5446 1714 1 1 = true := by decide +kernel

private theorem partBoth1250k24_24_14 : entry policyBoth1250k24 24 24 1714 0 1 1 = true := by decide +kernel

theorem cBoth1250k24_24 : Covers policyBoth1250k24 24 24 :=
  ChainAt.cons partBoth1250k24_24_0 (ChainAt.cons partBoth1250k24_24_1 (ChainAt.cons partBoth1250k24_24_2 (ChainAt.cons partBoth1250k24_24_3 (ChainAt.cons partBoth1250k24_24_4 (ChainAt.cons partBoth1250k24_24_5 (ChainAt.cons partBoth1250k24_24_6 (ChainAt.cons partBoth1250k24_24_7 (ChainAt.cons partBoth1250k24_24_8 (ChainAt.cons partBoth1250k24_24_9 (ChainAt.cons partBoth1250k24_24_10 (ChainAt.cons partBoth1250k24_24_11 (ChainAt.cons partBoth1250k24_24_12 (ChainAt.cons partBoth1250k24_24_13 (ChainAt.endAt partBoth1250k24_24_14))))))))))))))

theorem tableBoth1250k24 : Table policyBoth1250k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1250k24_24⟩

end Conjectures.Erdos272.ShortBound.Slope

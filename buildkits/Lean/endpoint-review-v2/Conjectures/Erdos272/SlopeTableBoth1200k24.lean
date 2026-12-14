module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1249 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k24 : Mid.Policy := ⟨1200, 1249, 7, 5, 14379, 96466, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k24 : WorstPoint.checkGains 24 57492 1200 50 = true := by decide +kernel

private theorem partBoth1200k24_24_0 : entry policyBoth1200k24 24 24 254000 190069 2 1 = true := by decide +kernel

private theorem partBoth1200k24_24_1 : entry policyBoth1200k24 24 24 190069 135658 3 1 = true := by decide +kernel

private theorem partBoth1200k24_24_2 : entry policyBoth1200k24 24 24 135658 107520 4 1 = true := by decide +kernel

private theorem partBoth1200k24_24_3 : entry policyBoth1200k24 24 24 107520 78747 5 1 = true := by decide +kernel

private theorem partBoth1200k24_24_4 : entry policyBoth1200k24 24 24 78747 66543 5 1 = true := by decide +kernel

private theorem partBoth1200k24_24_5 : entry policyBoth1200k24 24 24 66543 60662 5 1 = true := by decide +kernel

private theorem partBoth1200k24_24_6 : entry policyBoth1200k24 24 24 60662 56055 6 1 = true := by decide +kernel

private theorem partBoth1200k24_24_7 : entry policyBoth1200k24 24 24 56055 53214 6 1 = true := by decide +kernel

private theorem partBoth1200k24_24_8 : entry policyBoth1200k24 24 24 53214 51453 6 1 = true := by decide +kernel

private theorem partBoth1200k24_24_9 : entry policyBoth1200k24 24 24 51453 49408 5 0 = true := by decide +kernel

private theorem partBoth1200k24_24_10 : entry policyBoth1200k24 24 24 49408 46175 5 0 = true := by decide +kernel

private theorem partBoth1200k24_24_11 : entry policyBoth1200k24 24 24 46175 41046 5 0 = true := by decide +kernel

private theorem partBoth1200k24_24_12 : entry policyBoth1200k24 24 24 41046 32544 5 0 = true := by decide +kernel

private theorem partBoth1200k24_24_13 : entry policyBoth1200k24 24 24 32544 19949 4 0 = true := by decide +kernel

private theorem partBoth1200k24_24_14 : entry policyBoth1200k24 24 24 19949 0 3 0 = true := by decide +kernel

theorem cBoth1200k24_24 : Covers policyBoth1200k24 24 24 :=
  ChainAt.cons partBoth1200k24_24_0 (ChainAt.cons partBoth1200k24_24_1 (ChainAt.cons partBoth1200k24_24_2 (ChainAt.cons partBoth1200k24_24_3 (ChainAt.cons partBoth1200k24_24_4 (ChainAt.cons partBoth1200k24_24_5 (ChainAt.cons partBoth1200k24_24_6 (ChainAt.cons partBoth1200k24_24_7 (ChainAt.cons partBoth1200k24_24_8 (ChainAt.cons partBoth1200k24_24_9 (ChainAt.cons partBoth1200k24_24_10 (ChainAt.cons partBoth1200k24_24_11 (ChainAt.cons partBoth1200k24_24_12 (ChainAt.cons partBoth1200k24_24_13 (ChainAt.endAt partBoth1200k24_24_14))))))))))))))

theorem tableBoth1200k24 : Table policyBoth1200k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k24_24⟩

end Conjectures.Erdos272.ShortBound.Slope

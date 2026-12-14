module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1279 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k20 : Mid.Policy := ⟨1200, 1279, 7, 5, 14463, 94590, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k20 : WorstPoint.checkGains 20 49151 1200 80 = true := by decide +kernel

private theorem partBoth1200k20_20_0 : entry policyBoth1200k20 20 20 254000 229577 1 1 = true := by decide +kernel

private theorem partBoth1200k20_20_1 : entry policyBoth1200k20 20 20 229577 129594 2 1 = true := by decide +kernel

private theorem partBoth1200k20_20_2 : entry policyBoth1200k20 20 20 129594 98356 3 1 = true := by decide +kernel

private theorem partBoth1200k20_20_3 : entry policyBoth1200k20 20 20 98356 74605 3 1 = true := by decide +kernel

private theorem partBoth1200k20_20_4 : entry policyBoth1200k20 20 20 74605 55715 4 1 = true := by decide +kernel

private theorem partBoth1200k20_20_5 : entry policyBoth1200k20 20 20 55715 45750 4 1 = true := by decide +kernel

private theorem partBoth1200k20_20_6 : entry policyBoth1200k20 20 20 45750 39776 4 1 = true := by decide +kernel

private theorem partBoth1200k20_20_7 : entry policyBoth1200k20 20 20 39776 35979 4 1 = true := by decide +kernel

private theorem partBoth1200k20_20_8 : entry policyBoth1200k20 20 20 35979 31884 5 1 = true := by decide +kernel

private theorem partBoth1200k20_20_9 : entry policyBoth1200k20 20 20 31884 28620 5 1 = true := by decide +kernel

private theorem partBoth1200k20_20_10 : entry policyBoth1200k20 20 20 28620 25899 5 1 = true := by decide +kernel

private theorem partBoth1200k20_20_11 : entry policyBoth1200k20 20 20 25899 23769 5 1 = true := by decide +kernel

private theorem partBoth1200k20_20_12 : entry policyBoth1200k20 20 20 23769 21224 5 1 = true := by decide +kernel

private theorem partBoth1200k20_20_13 : entry policyBoth1200k20 20 20 21224 18963 5 1 = true := by decide +kernel

private theorem partBoth1200k20_20_14 : entry policyBoth1200k20 20 20 18963 16140 5 1 = true := by decide +kernel

private theorem partBoth1200k20_20_15 : entry policyBoth1200k20 20 20 16140 11183 4 0 = true := by decide +kernel

private theorem partBoth1200k20_20_16 : entry policyBoth1200k20 20 20 11183 0 3 0 = true := by decide +kernel

theorem cBoth1200k20_20 : Covers policyBoth1200k20 20 20 :=
  ChainAt.cons partBoth1200k20_20_0 (ChainAt.cons partBoth1200k20_20_1 (ChainAt.cons partBoth1200k20_20_2 (ChainAt.cons partBoth1200k20_20_3 (ChainAt.cons partBoth1200k20_20_4 (ChainAt.cons partBoth1200k20_20_5 (ChainAt.cons partBoth1200k20_20_6 (ChainAt.cons partBoth1200k20_20_7 (ChainAt.cons partBoth1200k20_20_8 (ChainAt.cons partBoth1200k20_20_9 (ChainAt.cons partBoth1200k20_20_10 (ChainAt.cons partBoth1200k20_20_11 (ChainAt.cons partBoth1200k20_20_12 (ChainAt.cons partBoth1200k20_20_13 (ChainAt.cons partBoth1200k20_20_14 (ChainAt.cons partBoth1200k20_20_15 (ChainAt.endAt partBoth1200k20_20_16))))))))))))))))

theorem tableBoth1200k20 : Table policyBoth1200k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k20_20⟩

end Conjectures.Erdos272.ShortBound.Slope

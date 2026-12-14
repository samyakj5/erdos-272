module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1319 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k19 : Mid.Policy := ⟨1200, 1319, 7, 5, 14567, 93897, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k19 : WorstPoint.checkGains 19 46865 1200 120 = true := by decide +kernel

private theorem partBoth1200k19_19_0 : entry policyBoth1200k19 19 19 254000 197770 1 1 = true := by decide +kernel

private theorem partBoth1200k19_19_1 : entry policyBoth1200k19 19 19 197770 119377 2 1 = true := by decide +kernel

private theorem partBoth1200k19_19_2 : entry policyBoth1200k19 19 19 119377 84076 3 1 = true := by decide +kernel

private theorem partBoth1200k19_19_3 : entry policyBoth1200k19 19 19 84076 64313 3 1 = true := by decide +kernel

private theorem partBoth1200k19_19_4 : entry policyBoth1200k19 19 19 64313 49659 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_5 : entry policyBoth1200k19 19 19 49659 40405 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_6 : entry policyBoth1200k19 19 19 40405 34252 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_7 : entry policyBoth1200k19 19 19 34252 30036 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_8 : entry policyBoth1200k19 19 19 30036 27206 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_9 : entry policyBoth1200k19 19 19 27206 25335 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_10 : entry policyBoth1200k19 19 19 25335 22944 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_11 : entry policyBoth1200k19 19 19 22944 21316 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_12 : entry policyBoth1200k19 19 19 21316 19378 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_13 : entry policyBoth1200k19 19 19 19378 17568 4 1 = true := by decide +kernel

private theorem partBoth1200k19_19_14 : entry policyBoth1200k19 19 19 17568 14282 5 1 = true := by decide +kernel

private theorem partBoth1200k19_19_15 : entry policyBoth1200k19 19 19 14282 10209 5 1 = true := by decide +kernel

private theorem partBoth1200k19_19_16 : entry policyBoth1200k19 19 19 10209 3284 3 0 = true := by decide +kernel

private theorem partBoth1200k19_19_17 : entry policyBoth1200k19 19 19 3284 0 2 0 = true := by decide +kernel

theorem cBoth1200k19_19 : Covers policyBoth1200k19 19 19 :=
  ChainAt.cons partBoth1200k19_19_0 (ChainAt.cons partBoth1200k19_19_1 (ChainAt.cons partBoth1200k19_19_2 (ChainAt.cons partBoth1200k19_19_3 (ChainAt.cons partBoth1200k19_19_4 (ChainAt.cons partBoth1200k19_19_5 (ChainAt.cons partBoth1200k19_19_6 (ChainAt.cons partBoth1200k19_19_7 (ChainAt.cons partBoth1200k19_19_8 (ChainAt.cons partBoth1200k19_19_9 (ChainAt.cons partBoth1200k19_19_10 (ChainAt.cons partBoth1200k19_19_11 (ChainAt.cons partBoth1200k19_19_12 (ChainAt.cons partBoth1200k19_19_13 (ChainAt.cons partBoth1200k19_19_14 (ChainAt.cons partBoth1200k19_19_15 (ChainAt.cons partBoth1200k19_19_16 (ChainAt.endAt partBoth1200k19_19_17)))))))))))))))))

theorem tableBoth1200k19 : Table policyBoth1200k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k19_19⟩

end Conjectures.Erdos272.ShortBound.Slope

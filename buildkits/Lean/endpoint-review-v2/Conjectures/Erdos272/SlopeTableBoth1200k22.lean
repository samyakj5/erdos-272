module

public import Conjectures.Erdos272.SlopeChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1200 through 1229 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Slope

def policyBoth1200k22 : Mid.Policy := ⟨1200, 1229, 7, 5, 14318, 95822, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1200k22 : WorstPoint.checkGains 22 53488 1200 30 = true := by decide +kernel

private theorem partBoth1200k22_22_0 : entry policyBoth1200k22 22 22 254000 157739 2 1 = true := by decide +kernel

private theorem partBoth1200k22_22_1 : entry policyBoth1200k22 22 22 157739 111683 3 1 = true := by decide +kernel

private theorem partBoth1200k22_22_2 : entry policyBoth1200k22 22 22 111683 79517 4 1 = true := by decide +kernel

private theorem partBoth1200k22_22_3 : entry policyBoth1200k22 22 22 79517 63922 4 1 = true := by decide +kernel

private theorem partBoth1200k22_22_4 : entry policyBoth1200k22 22 22 63922 51350 5 1 = true := by decide +kernel

private theorem partBoth1200k22_22_5 : entry policyBoth1200k22 22 22 51350 44133 5 1 = true := by decide +kernel

private theorem partBoth1200k22_22_6 : entry policyBoth1200k22 22 22 44133 39650 5 1 = true := by decide +kernel

private theorem partBoth1200k22_22_7 : entry policyBoth1200k22 22 22 39650 36821 5 1 = true := by decide +kernel

private theorem partBoth1200k22_22_8 : entry policyBoth1200k22 22 22 36821 34988 5 1 = true := by decide +kernel

private theorem partBoth1200k22_22_9 : entry policyBoth1200k22 22 22 34988 33757 5 1 = true := by decide +kernel

private theorem partBoth1200k22_22_10 : entry policyBoth1200k22 22 22 33757 32892 5 1 = true := by decide +kernel

private theorem partBoth1200k22_22_11 : entry policyBoth1200k22 22 22 32892 32328 5 1 = true := by decide +kernel

private theorem partBoth1200k22_22_12 : entry policyBoth1200k22 22 22 32328 31506 5 0 = true := by decide +kernel

private theorem partBoth1200k22_22_13 : entry policyBoth1200k22 22 22 31506 29968 5 0 = true := by decide +kernel

private theorem partBoth1200k22_22_14 : entry policyBoth1200k22 22 22 29968 26720 5 0 = true := by decide +kernel

private theorem partBoth1200k22_22_15 : entry policyBoth1200k22 22 22 26720 20673 4 0 = true := by decide +kernel

private theorem partBoth1200k22_22_16 : entry policyBoth1200k22 22 22 20673 6279 4 0 = true := by decide +kernel

private theorem partBoth1200k22_22_17 : entry policyBoth1200k22 22 22 6279 0 2 0 = true := by decide +kernel

theorem cBoth1200k22_22 : Covers policyBoth1200k22 22 22 :=
  ChainAt.cons partBoth1200k22_22_0 (ChainAt.cons partBoth1200k22_22_1 (ChainAt.cons partBoth1200k22_22_2 (ChainAt.cons partBoth1200k22_22_3 (ChainAt.cons partBoth1200k22_22_4 (ChainAt.cons partBoth1200k22_22_5 (ChainAt.cons partBoth1200k22_22_6 (ChainAt.cons partBoth1200k22_22_7 (ChainAt.cons partBoth1200k22_22_8 (ChainAt.cons partBoth1200k22_22_9 (ChainAt.cons partBoth1200k22_22_10 (ChainAt.cons partBoth1200k22_22_11 (ChainAt.cons partBoth1200k22_22_12 (ChainAt.cons partBoth1200k22_22_13 (ChainAt.cons partBoth1200k22_22_14 (ChainAt.cons partBoth1200k22_22_15 (ChainAt.cons partBoth1200k22_22_16 (ChainAt.endAt partBoth1200k22_22_17)))))))))))))))))

theorem tableBoth1200k22 : Table policyBoth1200k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1200k22_22⟩

end Conjectures.Erdos272.ShortBound.Slope

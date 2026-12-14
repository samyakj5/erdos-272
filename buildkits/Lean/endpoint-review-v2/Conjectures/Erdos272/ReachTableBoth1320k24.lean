module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1355 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k24 : Mid.Policy := ⟨1320, 1355, 0, 0, 13332, 96034, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k24 : WorstPoint.checkGains 24 59587 1320 36 = true := by decide +kernel

private theorem partBoth1320k24_24_0 : entry policyBoth1320k24 24 24 254000 175981 2 1 = true := by decide +kernel

private theorem partBoth1320k24_24_1 : entry policyBoth1320k24 24 24 175981 124717 3 1 = true := by decide +kernel

private theorem partBoth1320k24_24_2 : entry policyBoth1320k24 24 24 124717 93929 4 1 = true := by decide +kernel

private theorem partBoth1320k24_24_3 : entry policyBoth1320k24 24 24 93929 71601 5 1 = true := by decide +kernel

private theorem partBoth1320k24_24_4 : entry policyBoth1320k24 24 24 71601 62502 5 1 = true := by decide +kernel

private theorem partBoth1320k24_24_5 : entry policyBoth1320k24 24 24 62502 56161 6 1 = true := by decide +kernel

private theorem partBoth1320k24_24_6 : entry policyBoth1320k24 24 24 56161 52343 6 1 = true := by decide +kernel

private theorem partBoth1320k24_24_7 : entry policyBoth1320k24 24 24 52343 50090 6 1 = true := by decide +kernel

private theorem partBoth1320k24_24_8 : entry policyBoth1320k24 24 24 50090 48860 6 1 = true := by decide +kernel

private theorem partBoth1320k24_24_9 : entry policyBoth1320k24 24 24 48860 47926 6 1 = true := by decide +kernel

private theorem partBoth1320k24_24_10 : entry policyBoth1320k24 24 24 47926 47467 6 1 = true := by decide +kernel

private theorem partBoth1320k24_24_11 : entry policyBoth1320k24 24 24 47467 46971 5 0 = true := by decide +kernel

private theorem partBoth1320k24_24_12 : entry policyBoth1320k24 24 24 46971 46068 5 0 = true := by decide +kernel

private theorem partBoth1320k24_24_13 : entry policyBoth1320k24 24 24 46068 44544 5 0 = true := by decide +kernel

private theorem partBoth1320k24_24_14 : entry policyBoth1320k24 24 24 44544 42028 5 0 = true := by decide +kernel

private theorem partBoth1320k24_24_15 : entry policyBoth1320k24 24 24 42028 37932 5 0 = true := by decide +kernel

private theorem partBoth1320k24_24_16 : entry policyBoth1320k24 24 24 37932 30894 5 0 = true := by decide +kernel

private theorem partBoth1320k24_24_17 : entry policyBoth1320k24 24 24 30894 20715 4 0 = true := by decide +kernel

private theorem partBoth1320k24_24_18 : entry policyBoth1320k24 24 24 20715 6159 3 0 = true := by decide +kernel

private theorem partBoth1320k24_24_19 : entry policyBoth1320k24 24 24 6159 0 2 0 = true := by decide +kernel

theorem cBoth1320k24_24 : Covers policyBoth1320k24 24 24 :=
  ChainAt.cons partBoth1320k24_24_0 (ChainAt.cons partBoth1320k24_24_1 (ChainAt.cons partBoth1320k24_24_2 (ChainAt.cons partBoth1320k24_24_3 (ChainAt.cons partBoth1320k24_24_4 (ChainAt.cons partBoth1320k24_24_5 (ChainAt.cons partBoth1320k24_24_6 (ChainAt.cons partBoth1320k24_24_7 (ChainAt.cons partBoth1320k24_24_8 (ChainAt.cons partBoth1320k24_24_9 (ChainAt.cons partBoth1320k24_24_10 (ChainAt.cons partBoth1320k24_24_11 (ChainAt.cons partBoth1320k24_24_12 (ChainAt.cons partBoth1320k24_24_13 (ChainAt.cons partBoth1320k24_24_14 (ChainAt.cons partBoth1320k24_24_15 (ChainAt.cons partBoth1320k24_24_16 (ChainAt.cons partBoth1320k24_24_17 (ChainAt.cons partBoth1320k24_24_18 (ChainAt.endAt partBoth1320k24_24_19)))))))))))))))))))

theorem tableBoth1320k24 : Table policyBoth1320k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k24_24⟩

end Conjectures.Erdos272.ShortBound.Reach

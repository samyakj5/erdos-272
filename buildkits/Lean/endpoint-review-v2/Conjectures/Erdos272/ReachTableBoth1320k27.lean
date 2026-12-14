module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1449 with witness sizes from 27 to 27. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k27 : Mid.Policy := ⟨1320, 1449, 0, 0, 13551, 96354, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k27 : WorstPoint.checkGains 27 65214 1320 130 = true := by decide +kernel

private theorem partBoth1320k27_27_0 : entry policyBoth1320k27 27 27 254000 163621 3 1 = true := by decide +kernel

private theorem partBoth1320k27_27_1 : entry policyBoth1320k27 27 27 163621 117415 5 1 = true := by decide +kernel

private theorem partBoth1320k27_27_2 : entry policyBoth1320k27 27 27 117415 100350 5 1 = true := by decide +kernel

private theorem partBoth1320k27_27_3 : entry policyBoth1320k27 27 27 100350 87117 6 1 = true := by decide +kernel

private theorem partBoth1320k27_27_4 : entry policyBoth1320k27 27 27 87117 81318 6 1 = true := by decide +kernel

private theorem partBoth1320k27_27_5 : entry policyBoth1320k27 27 27 81318 76525 6 0 = true := by decide +kernel

private theorem partBoth1320k27_27_6 : entry policyBoth1320k27 27 27 76525 70705 6 0 = true := by decide +kernel

private theorem partBoth1320k27_27_7 : entry policyBoth1320k27 27 27 70705 64942 5 0 = true := by decide +kernel

private theorem partBoth1320k27_27_8 : entry policyBoth1320k27 27 27 64942 57112 5 0 = true := by decide +kernel

private theorem partBoth1320k27_27_9 : entry policyBoth1320k27 27 27 57112 46108 5 0 = true := by decide +kernel

private theorem partBoth1320k27_27_10 : entry policyBoth1320k27 27 27 46108 30068 5 0 = true := by decide +kernel

private theorem partBoth1320k27_27_11 : entry policyBoth1320k27 27 27 30068 7340 4 0 = true := by decide +kernel

private theorem partBoth1320k27_27_12 : entry policyBoth1320k27 27 27 7340 0 2 0 = true := by decide +kernel

theorem cBoth1320k27_27 : Covers policyBoth1320k27 27 27 :=
  ChainAt.cons partBoth1320k27_27_0 (ChainAt.cons partBoth1320k27_27_1 (ChainAt.cons partBoth1320k27_27_2 (ChainAt.cons partBoth1320k27_27_3 (ChainAt.cons partBoth1320k27_27_4 (ChainAt.cons partBoth1320k27_27_5 (ChainAt.cons partBoth1320k27_27_6 (ChainAt.cons partBoth1320k27_27_7 (ChainAt.cons partBoth1320k27_27_8 (ChainAt.cons partBoth1320k27_27_9 (ChainAt.cons partBoth1320k27_27_10 (ChainAt.cons partBoth1320k27_27_11 (ChainAt.endAt partBoth1320k27_27_12))))))))))))

theorem tableBoth1320k27 : Table policyBoth1320k27 27 27 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k27_27⟩

end Conjectures.Erdos272.ShortBound.Reach

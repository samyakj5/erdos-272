module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1410 through 1499 with witness sizes from 24 to 24. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1410k24 : Mid.Policy := ⟨1410, 1499, 0, 0, 12790, 95320, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1410k24 : WorstPoint.checkGains 24 61083 1410 90 = true := by decide +kernel

private theorem partBoth1410k24_24_0 : entry policyBoth1410k24 24 24 254000 163578 2 1 = true := by decide +kernel

private theorem partBoth1410k24_24_1 : entry policyBoth1410k24 24 24 163578 116411 3 1 = true := by decide +kernel

private theorem partBoth1410k24_24_2 : entry policyBoth1410k24 24 24 116411 83500 4 1 = true := by decide +kernel

private theorem partBoth1410k24_24_3 : entry policyBoth1410k24 24 24 83500 63362 5 1 = true := by decide +kernel

private theorem partBoth1410k24_24_4 : entry policyBoth1410k24 24 24 63362 54004 5 1 = true := by decide +kernel

private theorem partBoth1410k24_24_5 : entry policyBoth1410k24 24 24 54004 49211 5 1 = true := by decide +kernel

private theorem partBoth1410k24_24_6 : entry policyBoth1410k24 24 24 49211 44811 6 1 = true := by decide +kernel

private theorem partBoth1410k24_24_7 : entry policyBoth1410k24 24 24 44811 41705 6 1 = true := by decide +kernel

private theorem partBoth1410k24_24_8 : entry policyBoth1410k24 24 24 41705 39588 6 1 = true := by decide +kernel

private theorem partBoth1410k24_24_9 : entry policyBoth1410k24 24 24 39588 38235 6 1 = true := by decide +kernel

private theorem partBoth1410k24_24_10 : entry policyBoth1410k24 24 24 38235 36706 5 0 = true := by decide +kernel

private theorem partBoth1410k24_24_11 : entry policyBoth1410k24 24 24 36706 33838 5 0 = true := by decide +kernel

private theorem partBoth1410k24_24_12 : entry policyBoth1410k24 24 24 33838 28737 5 0 = true := by decide +kernel

private theorem partBoth1410k24_24_13 : entry policyBoth1410k24 24 24 28737 21330 4 0 = true := by decide +kernel

private theorem partBoth1410k24_24_14 : entry policyBoth1410k24 24 24 21330 4141 4 0 = true := by decide +kernel

private theorem partBoth1410k24_24_15 : entry policyBoth1410k24 24 24 4141 0 1 1 = true := by decide +kernel

theorem cBoth1410k24_24 : Covers policyBoth1410k24 24 24 :=
  ChainAt.cons partBoth1410k24_24_0 (ChainAt.cons partBoth1410k24_24_1 (ChainAt.cons partBoth1410k24_24_2 (ChainAt.cons partBoth1410k24_24_3 (ChainAt.cons partBoth1410k24_24_4 (ChainAt.cons partBoth1410k24_24_5 (ChainAt.cons partBoth1410k24_24_6 (ChainAt.cons partBoth1410k24_24_7 (ChainAt.cons partBoth1410k24_24_8 (ChainAt.cons partBoth1410k24_24_9 (ChainAt.cons partBoth1410k24_24_10 (ChainAt.cons partBoth1410k24_24_11 (ChainAt.cons partBoth1410k24_24_12 (ChainAt.cons partBoth1410k24_24_13 (ChainAt.cons partBoth1410k24_24_14 (ChainAt.endAt partBoth1410k24_24_15)))))))))))))))

theorem tableBoth1410k24 : Table policyBoth1410k24 24 24 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1410k24_24⟩

end Conjectures.Erdos272.ShortBound.Reach

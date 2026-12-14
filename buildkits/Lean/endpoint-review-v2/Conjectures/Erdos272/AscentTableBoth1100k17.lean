module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1189 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k17 : Mid.Policy := ⟨1100, 1189, 7, 5, 8986, 93703, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k17 : WorstPoint.checkGains 17 41839 1100 90 = true := by decide +kernel

private theorem partBoth1100k17_17_0 : entry policyBoth1100k17 17 17 254000 159934 1 1 = true := by decide +kernel

private theorem partBoth1100k17_17_1 : entry policyBoth1100k17 17 17 159934 104552 2 1 = true := by decide +kernel

private theorem partBoth1100k17_17_2 : entry policyBoth1100k17 17 17 104552 82973 2 1 = true := by decide +kernel

private theorem partBoth1100k17_17_3 : entry policyBoth1100k17 17 17 82973 60527 3 1 = true := by decide +kernel

private theorem partBoth1100k17_17_4 : entry policyBoth1100k17 17 17 60527 49821 3 1 = true := by decide +kernel

private theorem partBoth1100k17_17_5 : entry policyBoth1100k17 17 17 49821 43534 3 1 = true := by decide +kernel

private theorem partBoth1100k17_17_6 : entry policyBoth1100k17 17 17 43534 39554 3 1 = true := by decide +kernel

private theorem partBoth1100k17_17_7 : entry policyBoth1100k17 17 17 39554 34806 4 1 = true := by decide +kernel

private theorem partBoth1100k17_17_8 : entry policyBoth1100k17 17 17 34806 30848 4 1 = true := by decide +kernel

private theorem partBoth1100k17_17_9 : entry policyBoth1100k17 17 17 30848 27645 4 1 = true := by decide +kernel

private theorem partBoth1100k17_17_10 : entry policyBoth1100k17 17 17 27645 24988 4 1 = true := by decide +kernel

private theorem partBoth1100k17_17_11 : entry policyBoth1100k17 17 17 24988 22877 4 1 = true := by decide +kernel

private theorem partBoth1100k17_17_12 : entry policyBoth1100k17 17 17 22877 19911 4 1 = true := by decide +kernel

private theorem partBoth1100k17_17_13 : entry policyBoth1100k17 17 17 19911 17067 4 1 = true := by decide +kernel

private theorem partBoth1100k17_17_14 : entry policyBoth1100k17 17 17 17067 13729 4 1 = true := by decide +kernel

private theorem partBoth1100k17_17_15 : entry policyBoth1100k17 17 17 13729 9315 4 1 = true := by decide +kernel

private theorem partBoth1100k17_17_16 : entry policyBoth1100k17 17 17 9315 0 3 0 = true := by decide +kernel

theorem cBoth1100k17_17 : Covers policyBoth1100k17 17 17 :=
  ChainAt.cons partBoth1100k17_17_0 (ChainAt.cons partBoth1100k17_17_1 (ChainAt.cons partBoth1100k17_17_2 (ChainAt.cons partBoth1100k17_17_3 (ChainAt.cons partBoth1100k17_17_4 (ChainAt.cons partBoth1100k17_17_5 (ChainAt.cons partBoth1100k17_17_6 (ChainAt.cons partBoth1100k17_17_7 (ChainAt.cons partBoth1100k17_17_8 (ChainAt.cons partBoth1100k17_17_9 (ChainAt.cons partBoth1100k17_17_10 (ChainAt.cons partBoth1100k17_17_11 (ChainAt.cons partBoth1100k17_17_12 (ChainAt.cons partBoth1100k17_17_13 (ChainAt.cons partBoth1100k17_17_14 (ChainAt.cons partBoth1100k17_17_15 (ChainAt.endAt partBoth1100k17_17_16))))))))))))))))

theorem tableBoth1100k17 : Table policyBoth1100k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k17_17⟩

end Conjectures.Erdos272.ShortBound.Ascent

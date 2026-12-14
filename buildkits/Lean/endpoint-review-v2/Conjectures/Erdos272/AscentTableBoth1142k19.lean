module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1142 through 1199 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1142k19 : Mid.Policy := ⟨1142, 1199, 7, 5, 8893, 94677, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1142k19 : WorstPoint.checkGains 19 46819 1142 58 = true := by decide +kernel

private theorem partBoth1142k19_19_0 : entry policyBoth1142k19 19 19 254000 211803 1 1 = true := by decide +kernel

private theorem partBoth1142k19_19_1 : entry policyBoth1142k19 19 19 211803 123520 2 1 = true := by decide +kernel

private theorem partBoth1142k19_19_2 : entry policyBoth1142k19 19 19 123520 87892 3 1 = true := by decide +kernel

private theorem partBoth1142k19_19_3 : entry policyBoth1142k19 19 19 87892 68102 3 1 = true := by decide +kernel

private theorem partBoth1142k19_19_4 : entry policyBoth1142k19 19 19 68102 52477 4 1 = true := by decide +kernel

private theorem partBoth1142k19_19_5 : entry policyBoth1142k19 19 19 52477 43443 4 1 = true := by decide +kernel

private theorem partBoth1142k19_19_6 : entry policyBoth1142k19 19 19 43443 37444 4 1 = true := by decide +kernel

private theorem partBoth1142k19_19_7 : entry policyBoth1142k19 19 19 37444 33449 4 1 = true := by decide +kernel

private theorem partBoth1142k19_19_8 : entry policyBoth1142k19 19 19 33449 30700 4 1 = true := by decide +kernel

private theorem partBoth1142k19_19_9 : entry policyBoth1142k19 19 19 30700 28841 4 1 = true := by decide +kernel

private theorem partBoth1142k19_19_10 : entry policyBoth1142k19 19 19 28841 27534 4 1 = true := by decide +kernel

private theorem partBoth1142k19_19_11 : entry policyBoth1142k19 19 19 27534 26506 4 1 = true := by decide +kernel

private theorem partBoth1142k19_19_12 : entry policyBoth1142k19 19 19 26506 25443 5 1 = true := by decide +kernel

private theorem partBoth1142k19_19_13 : entry policyBoth1142k19 19 19 25443 24424 5 1 = true := by decide +kernel

private theorem partBoth1142k19_19_14 : entry policyBoth1142k19 19 19 24424 23639 5 1 = true := by decide +kernel

private theorem partBoth1142k19_19_15 : entry policyBoth1142k19 19 19 23639 22335 5 1 = true := by decide +kernel

private theorem partBoth1142k19_19_16 : entry policyBoth1142k19 19 19 22335 20602 5 1 = true := by decide +kernel

private theorem partBoth1142k19_19_17 : entry policyBoth1142k19 19 19 20602 19140 5 1 = true := by decide +kernel

private theorem partBoth1142k19_19_18 : entry policyBoth1142k19 19 19 19140 14985 4 0 = true := by decide +kernel

private theorem partBoth1142k19_19_19 : entry policyBoth1142k19 19 19 14985 2139 4 0 = true := by decide +kernel

private theorem partBoth1142k19_19_20 : entry policyBoth1142k19 19 19 2139 0 1 1 = true := by decide +kernel

theorem cBoth1142k19_19 : Covers policyBoth1142k19 19 19 :=
  ChainAt.cons partBoth1142k19_19_0 (ChainAt.cons partBoth1142k19_19_1 (ChainAt.cons partBoth1142k19_19_2 (ChainAt.cons partBoth1142k19_19_3 (ChainAt.cons partBoth1142k19_19_4 (ChainAt.cons partBoth1142k19_19_5 (ChainAt.cons partBoth1142k19_19_6 (ChainAt.cons partBoth1142k19_19_7 (ChainAt.cons partBoth1142k19_19_8 (ChainAt.cons partBoth1142k19_19_9 (ChainAt.cons partBoth1142k19_19_10 (ChainAt.cons partBoth1142k19_19_11 (ChainAt.cons partBoth1142k19_19_12 (ChainAt.cons partBoth1142k19_19_13 (ChainAt.cons partBoth1142k19_19_14 (ChainAt.cons partBoth1142k19_19_15 (ChainAt.cons partBoth1142k19_19_16 (ChainAt.cons partBoth1142k19_19_17 (ChainAt.cons partBoth1142k19_19_18 (ChainAt.cons partBoth1142k19_19_19 (ChainAt.endAt partBoth1142k19_19_20))))))))))))))))))))

theorem tableBoth1142k19 : Table policyBoth1142k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1142k19_19⟩

end Conjectures.Erdos272.ShortBound.Ascent

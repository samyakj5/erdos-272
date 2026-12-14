module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1130 through 1155 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1130k22 : Mid.Policy := ⟨1130, 1155, 7, 5, 9155, 96406, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1130k22 : WorstPoint.checkGains 22 53280 1130 26 = true := by decide +kernel

private theorem partBoth1130k22_22_0 : entry policyBoth1130k22 22 22 254000 169282 2 1 = true := by decide +kernel

private theorem partBoth1130k22_22_1 : entry policyBoth1130k22 22 22 169282 120738 3 1 = true := by decide +kernel

private theorem partBoth1130k22_22_2 : entry policyBoth1130k22 22 22 120738 91994 4 1 = true := by decide +kernel

private theorem partBoth1130k22_22_3 : entry policyBoth1130k22 22 22 91994 75365 4 1 = true := by decide +kernel

private theorem partBoth1130k22_22_4 : entry policyBoth1130k22 22 22 75365 62798 5 1 = true := by decide +kernel

private theorem partBoth1130k22_22_5 : entry policyBoth1130k22 22 22 62798 56106 5 1 = true := by decide +kernel

private theorem partBoth1130k22_22_6 : entry policyBoth1130k22 22 22 56106 52209 5 1 = true := by decide +kernel

private theorem partBoth1130k22_22_7 : entry policyBoth1130k22 22 22 52209 49815 5 1 = true := by decide +kernel

private theorem partBoth1130k22_22_8 : entry policyBoth1130k22 22 22 49815 48541 5 1 = true := by decide +kernel

private theorem partBoth1130k22_22_9 : entry policyBoth1130k22 22 22 48541 47624 5 1 = true := by decide +kernel

private theorem partBoth1130k22_22_10 : entry policyBoth1130k22 22 22 47624 46846 5 0 = true := by decide +kernel

private theorem partBoth1130k22_22_11 : entry policyBoth1130k22 22 22 46846 45556 5 0 = true := by decide +kernel

private theorem partBoth1130k22_22_12 : entry policyBoth1130k22 22 22 45556 43437 5 0 = true := by decide +kernel

private theorem partBoth1130k22_22_13 : entry policyBoth1130k22 22 22 43437 39716 5 0 = true := by decide +kernel

private theorem partBoth1130k22_22_14 : entry policyBoth1130k22 22 22 39716 33055 5 0 = true := by decide +kernel

private theorem partBoth1130k22_22_15 : entry policyBoth1130k22 22 22 33055 22984 4 0 = true := by decide +kernel

private theorem partBoth1130k22_22_16 : entry policyBoth1130k22 22 22 22984 8826 3 0 = true := by decide +kernel

private theorem partBoth1130k22_22_17 : entry policyBoth1130k22 22 22 8826 0 2 0 = true := by decide +kernel

theorem cBoth1130k22_22 : Covers policyBoth1130k22 22 22 :=
  ChainAt.cons partBoth1130k22_22_0 (ChainAt.cons partBoth1130k22_22_1 (ChainAt.cons partBoth1130k22_22_2 (ChainAt.cons partBoth1130k22_22_3 (ChainAt.cons partBoth1130k22_22_4 (ChainAt.cons partBoth1130k22_22_5 (ChainAt.cons partBoth1130k22_22_6 (ChainAt.cons partBoth1130k22_22_7 (ChainAt.cons partBoth1130k22_22_8 (ChainAt.cons partBoth1130k22_22_9 (ChainAt.cons partBoth1130k22_22_10 (ChainAt.cons partBoth1130k22_22_11 (ChainAt.cons partBoth1130k22_22_12 (ChainAt.cons partBoth1130k22_22_13 (ChainAt.cons partBoth1130k22_22_14 (ChainAt.cons partBoth1130k22_22_15 (ChainAt.cons partBoth1130k22_22_16 (ChainAt.endAt partBoth1130k22_22_17)))))))))))))))))

theorem tableBoth1130k22 : Table policyBoth1130k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1130k22_22⟩

end Conjectures.Erdos272.ShortBound.Ascent

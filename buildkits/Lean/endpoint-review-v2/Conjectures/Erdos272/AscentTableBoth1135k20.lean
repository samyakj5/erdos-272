module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1135 through 1160 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1135k20 : Mid.Policy := ⟨1135, 1160, 7, 5, 8843, 95449, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1135k20 : WorstPoint.checkGains 20 49044 1135 26 = true := by decide +kernel

private theorem partBoth1135k20_20_0 : entry policyBoth1135k20 20 20 254000 139842 2 1 = true := by decide +kernel

private theorem partBoth1135k20_20_1 : entry policyBoth1135k20 20 20 139842 102297 3 1 = true := by decide +kernel

private theorem partBoth1135k20_20_2 : entry policyBoth1135k20 20 20 102297 79853 3 1 = true := by decide +kernel

private theorem partBoth1135k20_20_3 : entry policyBoth1135k20 20 20 79853 60536 4 1 = true := by decide +kernel

private theorem partBoth1135k20_20_4 : entry policyBoth1135k20 20 20 60536 50868 4 1 = true := by decide +kernel

private theorem partBoth1135k20_20_5 : entry policyBoth1135k20 20 20 50868 45380 4 1 = true := by decide +kernel

private theorem partBoth1135k20_20_6 : entry policyBoth1135k20 20 20 45380 40622 5 1 = true := by decide +kernel

private theorem partBoth1135k20_20_7 : entry policyBoth1135k20 20 20 40622 36938 5 1 = true := by decide +kernel

private theorem partBoth1135k20_20_8 : entry policyBoth1135k20 20 20 36938 34256 5 1 = true := by decide +kernel

private theorem partBoth1135k20_20_9 : entry policyBoth1135k20 20 20 34256 32342 5 1 = true := by decide +kernel

private theorem partBoth1135k20_20_10 : entry policyBoth1135k20 20 20 32342 30786 5 1 = true := by decide +kernel

private theorem partBoth1135k20_20_11 : entry policyBoth1135k20 20 20 30786 29604 5 1 = true := by decide +kernel

private theorem partBoth1135k20_20_12 : entry policyBoth1135k20 20 20 29604 28617 5 1 = true := by decide +kernel

private theorem partBoth1135k20_20_13 : entry policyBoth1135k20 20 20 28617 27924 5 1 = true := by decide +kernel

private theorem partBoth1135k20_20_14 : entry policyBoth1135k20 20 20 27924 27405 5 1 = true := by decide +kernel

private theorem partBoth1135k20_20_15 : entry policyBoth1135k20 20 20 27405 26561 4 0 = true := by decide +kernel

private theorem partBoth1135k20_20_16 : entry policyBoth1135k20 20 20 26561 24231 4 0 = true := by decide +kernel

private theorem partBoth1135k20_20_17 : entry policyBoth1135k20 20 20 24231 18340 4 0 = true := by decide +kernel

private theorem partBoth1135k20_20_18 : entry policyBoth1135k20 20 20 18340 2211 4 0 = true := by decide +kernel

private theorem partBoth1135k20_20_19 : entry policyBoth1135k20 20 20 2211 0 1 1 = true := by decide +kernel

theorem cBoth1135k20_20 : Covers policyBoth1135k20 20 20 :=
  ChainAt.cons partBoth1135k20_20_0 (ChainAt.cons partBoth1135k20_20_1 (ChainAt.cons partBoth1135k20_20_2 (ChainAt.cons partBoth1135k20_20_3 (ChainAt.cons partBoth1135k20_20_4 (ChainAt.cons partBoth1135k20_20_5 (ChainAt.cons partBoth1135k20_20_6 (ChainAt.cons partBoth1135k20_20_7 (ChainAt.cons partBoth1135k20_20_8 (ChainAt.cons partBoth1135k20_20_9 (ChainAt.cons partBoth1135k20_20_10 (ChainAt.cons partBoth1135k20_20_11 (ChainAt.cons partBoth1135k20_20_12 (ChainAt.cons partBoth1135k20_20_13 (ChainAt.cons partBoth1135k20_20_14 (ChainAt.cons partBoth1135k20_20_15 (ChainAt.cons partBoth1135k20_20_16 (ChainAt.cons partBoth1135k20_20_17 (ChainAt.cons partBoth1135k20_20_18 (ChainAt.endAt partBoth1135k20_20_19)))))))))))))))))))

theorem tableBoth1135k20 : Table policyBoth1135k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1135k20_20⟩

end Conjectures.Erdos272.ShortBound.Ascent

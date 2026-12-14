module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1102 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k20 : Mid.Policy := ⟨1100, 1102, 7, 5, 9022, 95931, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k20 : WorstPoint.checkGains 20 48980 1100 3 = true := by decide +kernel

private theorem partBoth1100k20_20_0 : entry policyBoth1100k20 20 20 254000 144813 2 1 = true := by decide +kernel

private theorem partBoth1100k20_20_1 : entry policyBoth1100k20 20 20 144813 104797 3 1 = true := by decide +kernel

private theorem partBoth1100k20_20_2 : entry policyBoth1100k20 20 20 104797 83287 3 1 = true := by decide +kernel

private theorem partBoth1100k20_20_3 : entry policyBoth1100k20 20 20 83287 63713 4 1 = true := by decide +kernel

private theorem partBoth1100k20_20_4 : entry policyBoth1100k20 20 20 63713 54307 4 1 = true := by decide +kernel

private theorem partBoth1100k20_20_5 : entry policyBoth1100k20 20 20 54307 49118 4 1 = true := by decide +kernel

private theorem partBoth1100k20_20_6 : entry policyBoth1100k20 20 20 49118 44126 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_7 : entry policyBoth1100k20 20 20 44126 40694 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_8 : entry policyBoth1100k20 20 20 40694 38283 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_9 : entry policyBoth1100k20 20 20 38283 36353 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_10 : entry policyBoth1100k20 20 20 36353 35032 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_11 : entry policyBoth1100k20 20 20 35032 33943 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_12 : entry policyBoth1100k20 20 20 33943 33154 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_13 : entry policyBoth1100k20 20 20 33154 32525 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_14 : entry policyBoth1100k20 20 20 32525 32055 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_15 : entry policyBoth1100k20 20 20 32055 31717 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_16 : entry policyBoth1100k20 20 20 31717 31491 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_17 : entry policyBoth1100k20 20 20 31491 31158 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_18 : entry policyBoth1100k20 20 20 31158 30925 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_19 : entry policyBoth1100k20 20 20 30925 30758 5 1 = true := by decide +kernel

private theorem partBoth1100k20_20_20 : entry policyBoth1100k20 20 20 30758 30634 5 0 = true := by decide +kernel

private theorem partBoth1100k20_20_21 : entry policyBoth1100k20 20 20 30634 30384 5 0 = true := by decide +kernel

private theorem partBoth1100k20_20_22 : entry policyBoth1100k20 20 20 30384 29868 5 0 = true := by decide +kernel

private theorem partBoth1100k20_20_23 : entry policyBoth1100k20 20 20 29868 28766 5 0 = true := by decide +kernel

private theorem partBoth1100k20_20_24 : entry policyBoth1100k20 20 20 28766 26643 4 0 = true := by decide +kernel

private theorem partBoth1100k20_20_25 : entry policyBoth1100k20 20 20 26643 21767 4 0 = true := by decide +kernel

private theorem partBoth1100k20_20_26 : entry policyBoth1100k20 20 20 21767 9228 4 0 = true := by decide +kernel

private theorem partBoth1100k20_20_27 : entry policyBoth1100k20 20 20 9228 0 2 0 = true := by decide +kernel

theorem cBoth1100k20_20 : Covers policyBoth1100k20 20 20 :=
  ChainAt.cons partBoth1100k20_20_0 (ChainAt.cons partBoth1100k20_20_1 (ChainAt.cons partBoth1100k20_20_2 (ChainAt.cons partBoth1100k20_20_3 (ChainAt.cons partBoth1100k20_20_4 (ChainAt.cons partBoth1100k20_20_5 (ChainAt.cons partBoth1100k20_20_6 (ChainAt.cons partBoth1100k20_20_7 (ChainAt.cons partBoth1100k20_20_8 (ChainAt.cons partBoth1100k20_20_9 (ChainAt.cons partBoth1100k20_20_10 (ChainAt.cons partBoth1100k20_20_11 (ChainAt.cons partBoth1100k20_20_12 (ChainAt.cons partBoth1100k20_20_13 (ChainAt.cons partBoth1100k20_20_14 (ChainAt.cons partBoth1100k20_20_15 (ChainAt.cons partBoth1100k20_20_16 (ChainAt.cons partBoth1100k20_20_17 (ChainAt.cons partBoth1100k20_20_18 (ChainAt.cons partBoth1100k20_20_19 (ChainAt.cons partBoth1100k20_20_20 (ChainAt.cons partBoth1100k20_20_21 (ChainAt.cons partBoth1100k20_20_22 (ChainAt.cons partBoth1100k20_20_23 (ChainAt.cons partBoth1100k20_20_24 (ChainAt.cons partBoth1100k20_20_25 (ChainAt.cons partBoth1100k20_20_26 (ChainAt.endAt partBoth1100k20_20_27)))))))))))))))))))))))))))

theorem tableBoth1100k20 : Table policyBoth1100k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k20_20⟩

end Conjectures.Erdos272.ShortBound.Ascent

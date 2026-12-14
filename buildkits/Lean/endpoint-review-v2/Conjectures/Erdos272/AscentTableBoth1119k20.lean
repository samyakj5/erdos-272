module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1119 through 1134 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1119k20 : Mid.Policy := ⟨1119, 1134, 7, 5, 8927, 95610, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1119k20 : WorstPoint.checkGains 20 48794 1119 16 = true := by decide +kernel

private theorem partBoth1119k20_20_0 : entry policyBoth1119k20 20 20 254000 142131 2 1 = true := by decide +kernel

private theorem partBoth1119k20_20_1 : entry policyBoth1119k20 20 20 142131 103593 3 1 = true := by decide +kernel

private theorem partBoth1119k20_20_2 : entry policyBoth1119k20 20 20 103593 81682 3 1 = true := by decide +kernel

private theorem partBoth1119k20_20_3 : entry policyBoth1119k20 20 20 81682 62254 4 1 = true := by decide +kernel

private theorem partBoth1119k20_20_4 : entry policyBoth1119k20 20 20 62254 52701 4 1 = true := by decide +kernel

private theorem partBoth1119k20_20_5 : entry policyBoth1119k20 20 20 52701 47337 4 1 = true := by decide +kernel

private theorem partBoth1119k20_20_6 : entry policyBoth1119k20 20 20 47337 42538 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_7 : entry policyBoth1119k20 20 20 42538 39156 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_8 : entry policyBoth1119k20 20 20 39156 36687 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_9 : entry policyBoth1119k20 20 20 36687 34683 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_10 : entry policyBoth1119k20 20 20 34683 33294 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_11 : entry policyBoth1119k20 20 20 33294 32123 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_12 : entry policyBoth1119k20 20 20 32123 31184 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_13 : entry policyBoth1119k20 20 20 31184 30512 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_14 : entry policyBoth1119k20 20 20 30512 29857 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_15 : entry policyBoth1119k20 20 20 29857 29394 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_16 : entry policyBoth1119k20 20 20 29394 29057 5 1 = true := by decide +kernel

private theorem partBoth1119k20_20_17 : entry policyBoth1119k20 20 20 29057 28735 5 0 = true := by decide +kernel

private theorem partBoth1119k20_20_18 : entry policyBoth1119k20 20 20 28735 28057 5 0 = true := by decide +kernel

private theorem partBoth1119k20_20_19 : entry policyBoth1119k20 20 20 28057 26708 4 0 = true := by decide +kernel

private theorem partBoth1119k20_20_20 : entry policyBoth1119k20 20 20 26708 23497 4 0 = true := by decide +kernel

private theorem partBoth1119k20_20_21 : entry policyBoth1119k20 20 20 23497 15231 4 0 = true := by decide +kernel

private theorem partBoth1119k20_20_22 : entry policyBoth1119k20 20 20 15231 0 3 0 = true := by decide +kernel

theorem cBoth1119k20_20 : Covers policyBoth1119k20 20 20 :=
  ChainAt.cons partBoth1119k20_20_0 (ChainAt.cons partBoth1119k20_20_1 (ChainAt.cons partBoth1119k20_20_2 (ChainAt.cons partBoth1119k20_20_3 (ChainAt.cons partBoth1119k20_20_4 (ChainAt.cons partBoth1119k20_20_5 (ChainAt.cons partBoth1119k20_20_6 (ChainAt.cons partBoth1119k20_20_7 (ChainAt.cons partBoth1119k20_20_8 (ChainAt.cons partBoth1119k20_20_9 (ChainAt.cons partBoth1119k20_20_10 (ChainAt.cons partBoth1119k20_20_11 (ChainAt.cons partBoth1119k20_20_12 (ChainAt.cons partBoth1119k20_20_13 (ChainAt.cons partBoth1119k20_20_14 (ChainAt.cons partBoth1119k20_20_15 (ChainAt.cons partBoth1119k20_20_16 (ChainAt.cons partBoth1119k20_20_17 (ChainAt.cons partBoth1119k20_20_18 (ChainAt.cons partBoth1119k20_20_19 (ChainAt.cons partBoth1119k20_20_20 (ChainAt.cons partBoth1119k20_20_21 (ChainAt.endAt partBoth1119k20_20_22))))))))))))))))))))))

theorem tableBoth1119k20 : Table policyBoth1119k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1119k20_20⟩

end Conjectures.Erdos272.ShortBound.Ascent

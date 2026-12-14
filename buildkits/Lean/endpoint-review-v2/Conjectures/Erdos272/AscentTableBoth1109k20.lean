module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1109 through 1118 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1109k20 : Mid.Policy := ⟨1109, 1118, 7, 5, 8981, 95789, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1109k20 : WorstPoint.checkGains 20 48980 1109 10 = true := by decide +kernel

private theorem partBoth1109k20_20_0 : entry policyBoth1109k20 20 20 254000 143520 2 1 = true := by decide +kernel

private theorem partBoth1109k20_20_1 : entry policyBoth1109k20 20 20 143520 104031 3 1 = true := by decide +kernel

private theorem partBoth1109k20_20_2 : entry policyBoth1109k20 20 20 104031 82462 3 1 = true := by decide +kernel

private theorem partBoth1109k20_20_3 : entry policyBoth1109k20 20 20 82462 62898 4 1 = true := by decide +kernel

private theorem partBoth1109k20_20_4 : entry policyBoth1109k20 20 20 62898 53408 4 1 = true := by decide +kernel

private theorem partBoth1109k20_20_5 : entry policyBoth1109k20 20 20 53408 48169 4 1 = true := by decide +kernel

private theorem partBoth1109k20_20_6 : entry policyBoth1109k20 20 20 48169 43306 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_7 : entry policyBoth1109k20 20 20 43306 39923 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_8 : entry policyBoth1109k20 20 20 39923 37518 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_9 : entry policyBoth1109k20 20 20 37518 35565 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_10 : entry policyBoth1109k20 20 20 35565 34236 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_11 : entry policyBoth1109k20 20 20 34236 33124 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_12 : entry policyBoth1109k20 20 20 33124 32209 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_13 : entry policyBoth1109k20 20 20 32209 31572 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_14 : entry policyBoth1109k20 20 20 31572 31125 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_15 : entry policyBoth1109k20 20 20 31125 30627 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_16 : entry policyBoth1109k20 20 20 30627 30297 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_17 : entry policyBoth1109k20 20 20 30297 30051 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_18 : entry policyBoth1109k20 20 20 30051 29880 5 1 = true := by decide +kernel

private theorem partBoth1109k20_20_19 : entry policyBoth1109k20 20 20 29880 29680 5 0 = true := by decide +kernel

private theorem partBoth1109k20_20_20 : entry policyBoth1109k20 20 20 29680 29266 5 0 = true := by decide +kernel

private theorem partBoth1109k20_20_21 : entry policyBoth1109k20 20 20 29266 28380 5 0 = true := by decide +kernel

private theorem partBoth1109k20_20_22 : entry policyBoth1109k20 20 20 28380 26617 4 0 = true := by decide +kernel

private theorem partBoth1109k20_20_23 : entry policyBoth1109k20 20 20 26617 22498 4 0 = true := by decide +kernel

private theorem partBoth1109k20_20_24 : entry policyBoth1109k20 20 20 22498 11688 4 0 = true := by decide +kernel

private theorem partBoth1109k20_20_25 : entry policyBoth1109k20 20 20 11688 942 2 0 = true := by decide +kernel

private theorem partBoth1109k20_20_26 : entry policyBoth1109k20 20 20 942 0 1 1 = true := by decide +kernel

theorem cBoth1109k20_20 : Covers policyBoth1109k20 20 20 :=
  ChainAt.cons partBoth1109k20_20_0 (ChainAt.cons partBoth1109k20_20_1 (ChainAt.cons partBoth1109k20_20_2 (ChainAt.cons partBoth1109k20_20_3 (ChainAt.cons partBoth1109k20_20_4 (ChainAt.cons partBoth1109k20_20_5 (ChainAt.cons partBoth1109k20_20_6 (ChainAt.cons partBoth1109k20_20_7 (ChainAt.cons partBoth1109k20_20_8 (ChainAt.cons partBoth1109k20_20_9 (ChainAt.cons partBoth1109k20_20_10 (ChainAt.cons partBoth1109k20_20_11 (ChainAt.cons partBoth1109k20_20_12 (ChainAt.cons partBoth1109k20_20_13 (ChainAt.cons partBoth1109k20_20_14 (ChainAt.cons partBoth1109k20_20_15 (ChainAt.cons partBoth1109k20_20_16 (ChainAt.cons partBoth1109k20_20_17 (ChainAt.cons partBoth1109k20_20_18 (ChainAt.cons partBoth1109k20_20_19 (ChainAt.cons partBoth1109k20_20_20 (ChainAt.cons partBoth1109k20_20_21 (ChainAt.cons partBoth1109k20_20_22 (ChainAt.cons partBoth1109k20_20_23 (ChainAt.cons partBoth1109k20_20_24 (ChainAt.cons partBoth1109k20_20_25 (ChainAt.endAt partBoth1109k20_20_26))))))))))))))))))))))))))

theorem tableBoth1109k20 : Table policyBoth1109k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1109k20_20⟩

end Conjectures.Erdos272.ShortBound.Ascent

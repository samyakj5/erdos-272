module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1421 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k20 : Mid.Policy := ⟨1320, 1421, 0, 0, 13488, 94052, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k20 : WorstPoint.checkGains 20 50971 1320 102 = true := by decide +kernel

private theorem partBoth1320k20_20_0 : entry policyBoth1320k20 20 20 254000 209736 1 1 = true := by decide +kernel

private theorem partBoth1320k20_20_1 : entry policyBoth1320k20 20 20 209736 123297 2 1 = true := by decide +kernel

private theorem partBoth1320k20_20_2 : entry policyBoth1320k20 20 20 123297 86460 3 1 = true := by decide +kernel

private theorem partBoth1320k20_20_3 : entry policyBoth1320k20 20 20 86460 70467 3 1 = true := by decide +kernel

private theorem partBoth1320k20_20_4 : entry policyBoth1320k20 20 20 70467 55896 4 1 = true := by decide +kernel

private theorem partBoth1320k20_20_5 : entry policyBoth1320k20 20 20 55896 48030 4 1 = true := by decide +kernel

private theorem partBoth1320k20_20_6 : entry policyBoth1320k20 20 20 48030 43370 4 1 = true := by decide +kernel

private theorem partBoth1320k20_20_7 : entry policyBoth1320k20 20 20 43370 40047 4 1 = true := by decide +kernel

private theorem partBoth1320k20_20_8 : entry policyBoth1320k20 20 20 40047 37924 4 1 = true := by decide +kernel

private theorem partBoth1320k20_20_9 : entry policyBoth1320k20 20 20 37924 36062 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_10 : entry policyBoth1320k20 20 20 36062 34456 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_11 : entry policyBoth1320k20 20 20 34456 33201 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_12 : entry policyBoth1320k20 20 20 33201 31954 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_13 : entry policyBoth1320k20 20 20 31954 31109 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_14 : entry policyBoth1320k20 20 20 31109 30524 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_15 : entry policyBoth1320k20 20 20 30524 29724 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_16 : entry policyBoth1320k20 20 20 29724 28994 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_17 : entry policyBoth1320k20 20 20 28994 28476 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_18 : entry policyBoth1320k20 20 20 28476 28130 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_19 : entry policyBoth1320k20 20 20 28130 27888 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_20 : entry policyBoth1320k20 20 20 27888 27719 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_21 : entry policyBoth1320k20 20 20 27719 27603 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_22 : entry policyBoth1320k20 20 20 27603 27301 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_23 : entry policyBoth1320k20 20 20 27301 27100 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_24 : entry policyBoth1320k20 20 20 27100 26958 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_25 : entry policyBoth1320k20 20 20 26958 26859 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_26 : entry policyBoth1320k20 20 20 26859 26788 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_27 : entry policyBoth1320k20 20 20 26788 26739 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_28 : entry policyBoth1320k20 20 20 26739 26699 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_29 : entry policyBoth1320k20 20 20 26699 26670 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_30 : entry policyBoth1320k20 20 20 26670 26294 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_31 : entry policyBoth1320k20 20 20 26294 25666 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_32 : entry policyBoth1320k20 20 20 25666 24851 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_33 : entry policyBoth1320k20 20 20 24851 24257 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_34 : entry policyBoth1320k20 20 20 24257 23443 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_35 : entry policyBoth1320k20 20 20 23443 22834 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_36 : entry policyBoth1320k20 20 20 22834 22377 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_37 : entry policyBoth1320k20 20 20 22377 21666 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_38 : entry policyBoth1320k20 20 20 21666 20363 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_39 : entry policyBoth1320k20 20 20 20363 18945 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_40 : entry policyBoth1320k20 20 20 18945 17410 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_41 : entry policyBoth1320k20 20 20 17410 15336 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_42 : entry policyBoth1320k20 20 20 15336 12748 5 1 = true := by decide +kernel

private theorem partBoth1320k20_20_43 : entry policyBoth1320k20 20 20 12748 4600 4 0 = true := by decide +kernel

private theorem partBoth1320k20_20_44 : entry policyBoth1320k20 20 20 4600 0 2 0 = true := by decide +kernel

theorem cBoth1320k20_20 : Covers policyBoth1320k20 20 20 :=
  ChainAt.cons partBoth1320k20_20_0 (ChainAt.cons partBoth1320k20_20_1 (ChainAt.cons partBoth1320k20_20_2 (ChainAt.cons partBoth1320k20_20_3 (ChainAt.cons partBoth1320k20_20_4 (ChainAt.cons partBoth1320k20_20_5 (ChainAt.cons partBoth1320k20_20_6 (ChainAt.cons partBoth1320k20_20_7 (ChainAt.cons partBoth1320k20_20_8 (ChainAt.cons partBoth1320k20_20_9 (ChainAt.cons partBoth1320k20_20_10 (ChainAt.cons partBoth1320k20_20_11 (ChainAt.cons partBoth1320k20_20_12 (ChainAt.cons partBoth1320k20_20_13 (ChainAt.cons partBoth1320k20_20_14 (ChainAt.cons partBoth1320k20_20_15 (ChainAt.cons partBoth1320k20_20_16 (ChainAt.cons partBoth1320k20_20_17 (ChainAt.cons partBoth1320k20_20_18 (ChainAt.cons partBoth1320k20_20_19 (ChainAt.cons partBoth1320k20_20_20 (ChainAt.cons partBoth1320k20_20_21 (ChainAt.cons partBoth1320k20_20_22 (ChainAt.cons partBoth1320k20_20_23 (ChainAt.cons partBoth1320k20_20_24 (ChainAt.cons partBoth1320k20_20_25 (ChainAt.cons partBoth1320k20_20_26 (ChainAt.cons partBoth1320k20_20_27 (ChainAt.cons partBoth1320k20_20_28 (ChainAt.cons partBoth1320k20_20_29 (ChainAt.cons partBoth1320k20_20_30 (ChainAt.cons partBoth1320k20_20_31 (ChainAt.cons partBoth1320k20_20_32 (ChainAt.cons partBoth1320k20_20_33 (ChainAt.cons partBoth1320k20_20_34 (ChainAt.cons partBoth1320k20_20_35 (ChainAt.cons partBoth1320k20_20_36 (ChainAt.cons partBoth1320k20_20_37 (ChainAt.cons partBoth1320k20_20_38 (ChainAt.cons partBoth1320k20_20_39 (ChainAt.cons partBoth1320k20_20_40 (ChainAt.cons partBoth1320k20_20_41 (ChainAt.cons partBoth1320k20_20_42 (ChainAt.cons partBoth1320k20_20_43 (ChainAt.endAt partBoth1320k20_20_44))))))))))))))))))))))))))))))))))))))))))))

theorem tableBoth1320k20 : Table policyBoth1320k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k20_20⟩

end Conjectures.Erdos272.ShortBound.Reach

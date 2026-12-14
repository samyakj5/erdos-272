module

public import Conjectures.Erdos272.ReachChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1320 through 1449 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Reach

def policyBoth1320k19 : Mid.Policy := ⟨1320, 1449, 0, 0, 13551, 93493, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1320k19 : WorstPoint.checkGains 19 48632 1320 130 = true := by decide +kernel

private theorem partBoth1320k19_19_0 : entry policyBoth1320k19 19 19 254000 180750 1 1 = true := by decide +kernel

private theorem partBoth1320k19_19_1 : entry policyBoth1320k19 19 19 180750 110968 2 1 = true := by decide +kernel

private theorem partBoth1320k19_19_2 : entry policyBoth1320k19 19 19 110968 75562 3 1 = true := by decide +kernel

private theorem partBoth1320k19_19_3 : entry policyBoth1320k19 19 19 75562 61641 3 1 = true := by decide +kernel

private theorem partBoth1320k19_19_4 : entry policyBoth1320k19 19 19 61641 50572 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_5 : entry policyBoth1320k19 19 19 50572 43620 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_6 : entry policyBoth1320k19 19 19 43620 38993 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_7 : entry policyBoth1320k19 19 19 38993 35400 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_8 : entry policyBoth1320k19 19 19 35400 32746 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_9 : entry policyBoth1320k19 19 19 32746 30878 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_10 : entry policyBoth1320k19 19 19 30878 29483 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_11 : entry policyBoth1320k19 19 19 29483 28400 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_12 : entry policyBoth1320k19 19 19 28400 27713 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_13 : entry policyBoth1320k19 19 19 27713 26691 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_14 : entry policyBoth1320k19 19 19 26691 25780 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_15 : entry policyBoth1320k19 19 19 25780 25196 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_16 : entry policyBoth1320k19 19 19 25196 24824 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_17 : entry policyBoth1320k19 19 19 24824 24580 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_18 : entry policyBoth1320k19 19 19 24580 24412 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_19 : entry policyBoth1320k19 19 19 24412 24314 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_20 : entry policyBoth1320k19 19 19 24314 24250 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_21 : entry policyBoth1320k19 19 19 24250 24199 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_22 : entry policyBoth1320k19 19 19 24199 23724 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_23 : entry policyBoth1320k19 19 19 23724 23415 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_24 : entry policyBoth1320k19 19 19 23415 22316 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_25 : entry policyBoth1320k19 19 19 22316 21526 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_26 : entry policyBoth1320k19 19 19 21526 20963 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_27 : entry policyBoth1320k19 19 19 20963 20547 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_28 : entry policyBoth1320k19 19 19 20547 20018 5 1 = true := by decide +kernel

private theorem partBoth1320k19_19_29 : entry policyBoth1320k19 19 19 20018 18936 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_30 : entry policyBoth1320k19 19 19 18936 17663 4 1 = true := by decide +kernel

private theorem partBoth1320k19_19_31 : entry policyBoth1320k19 19 19 17663 15924 5 1 = true := by decide +kernel

private theorem partBoth1320k19_19_32 : entry policyBoth1320k19 19 19 15924 13108 5 1 = true := by decide +kernel

private theorem partBoth1320k19_19_33 : entry policyBoth1320k19 19 19 13108 9090 5 1 = true := by decide +kernel

private theorem partBoth1320k19_19_34 : entry policyBoth1320k19 19 19 9090 1787 3 0 = true := by decide +kernel

private theorem partBoth1320k19_19_35 : entry policyBoth1320k19 19 19 1787 0 1 1 = true := by decide +kernel

theorem cBoth1320k19_19 : Covers policyBoth1320k19 19 19 :=
  ChainAt.cons partBoth1320k19_19_0 (ChainAt.cons partBoth1320k19_19_1 (ChainAt.cons partBoth1320k19_19_2 (ChainAt.cons partBoth1320k19_19_3 (ChainAt.cons partBoth1320k19_19_4 (ChainAt.cons partBoth1320k19_19_5 (ChainAt.cons partBoth1320k19_19_6 (ChainAt.cons partBoth1320k19_19_7 (ChainAt.cons partBoth1320k19_19_8 (ChainAt.cons partBoth1320k19_19_9 (ChainAt.cons partBoth1320k19_19_10 (ChainAt.cons partBoth1320k19_19_11 (ChainAt.cons partBoth1320k19_19_12 (ChainAt.cons partBoth1320k19_19_13 (ChainAt.cons partBoth1320k19_19_14 (ChainAt.cons partBoth1320k19_19_15 (ChainAt.cons partBoth1320k19_19_16 (ChainAt.cons partBoth1320k19_19_17 (ChainAt.cons partBoth1320k19_19_18 (ChainAt.cons partBoth1320k19_19_19 (ChainAt.cons partBoth1320k19_19_20 (ChainAt.cons partBoth1320k19_19_21 (ChainAt.cons partBoth1320k19_19_22 (ChainAt.cons partBoth1320k19_19_23 (ChainAt.cons partBoth1320k19_19_24 (ChainAt.cons partBoth1320k19_19_25 (ChainAt.cons partBoth1320k19_19_26 (ChainAt.cons partBoth1320k19_19_27 (ChainAt.cons partBoth1320k19_19_28 (ChainAt.cons partBoth1320k19_19_29 (ChainAt.cons partBoth1320k19_19_30 (ChainAt.cons partBoth1320k19_19_31 (ChainAt.cons partBoth1320k19_19_32 (ChainAt.cons partBoth1320k19_19_33 (ChainAt.cons partBoth1320k19_19_34 (ChainAt.endAt partBoth1320k19_19_35)))))))))))))))))))))))))))))))))))

theorem tableBoth1320k19 : Table policyBoth1320k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1320k19_19⟩

end Conjectures.Erdos272.ShortBound.Reach

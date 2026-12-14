module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1103 through 1108 with witness sizes from 20 to 20. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1103k20 : Mid.Policy := ⟨1103, 1108, 7, 5, 9012, 95853, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1103k20 : WorstPoint.checkGains 20 48871 1103 6 = true := by decide +kernel

private theorem partBoth1103k20_20_0 : entry policyBoth1103k20 20 20 254000 144410 2 1 = true := by decide +kernel

private theorem partBoth1103k20_20_1 : entry policyBoth1103k20 20 20 144410 104736 3 1 = true := by decide +kernel

private theorem partBoth1103k20_20_2 : entry policyBoth1103k20 20 20 104736 83218 3 1 = true := by decide +kernel

private theorem partBoth1103k20_20_3 : entry policyBoth1103k20 20 20 83218 63715 4 1 = true := by decide +kernel

private theorem partBoth1103k20_20_4 : entry policyBoth1103k20 20 20 63715 54299 4 1 = true := by decide +kernel

private theorem partBoth1103k20_20_5 : entry policyBoth1103k20 20 20 54299 49084 4 1 = true := by decide +kernel

private theorem partBoth1103k20_20_6 : entry policyBoth1103k20 20 20 49084 44116 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_7 : entry policyBoth1103k20 20 20 44116 40707 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_8 : entry policyBoth1103k20 20 20 40707 38286 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_9 : entry policyBoth1103k20 20 20 38286 36447 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_10 : entry policyBoth1103k20 20 20 36447 35084 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_11 : entry policyBoth1103k20 20 20 35084 33945 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_12 : entry policyBoth1103k20 20 20 33945 33132 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_13 : entry policyBoth1103k20 20 20 33132 32502 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_14 : entry policyBoth1103k20 20 20 32502 32043 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_15 : entry policyBoth1103k20 20 20 32043 31731 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_16 : entry policyBoth1103k20 20 20 31731 31501 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_17 : entry policyBoth1103k20 20 20 31501 31330 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_18 : entry policyBoth1103k20 20 20 31330 31056 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_19 : entry policyBoth1103k20 20 20 31056 30867 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_20 : entry policyBoth1103k20 20 20 30867 30720 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_21 : entry policyBoth1103k20 20 20 30720 30619 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_22 : entry policyBoth1103k20 20 20 30619 30556 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_23 : entry policyBoth1103k20 20 20 30556 30508 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_24 : entry policyBoth1103k20 20 20 30508 30472 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_25 : entry policyBoth1103k20 20 20 30472 30448 5 1 = true := by decide +kernel

private theorem partBoth1103k20_20_26 : entry policyBoth1103k20 20 20 30448 30400 5 0 = true := by decide +kernel

private theorem partBoth1103k20_20_27 : entry policyBoth1103k20 20 20 30400 30307 5 0 = true := by decide +kernel

private theorem partBoth1103k20_20_28 : entry policyBoth1103k20 20 20 30307 30117 5 0 = true := by decide +kernel

private theorem partBoth1103k20_20_29 : entry policyBoth1103k20 20 20 30117 29724 5 0 = true := by decide +kernel

private theorem partBoth1103k20_20_30 : entry policyBoth1103k20 20 20 29724 28886 5 0 = true := by decide +kernel

private theorem partBoth1103k20_20_31 : entry policyBoth1103k20 20 20 28886 27318 4 0 = true := by decide +kernel

private theorem partBoth1103k20_20_32 : entry policyBoth1103k20 20 20 27318 23679 4 0 = true := by decide +kernel

private theorem partBoth1103k20_20_33 : entry policyBoth1103k20 20 20 23679 14546 4 0 = true := by decide +kernel

private theorem partBoth1103k20_20_34 : entry policyBoth1103k20 20 20 14546 0 3 0 = true := by decide +kernel

theorem cBoth1103k20_20 : Covers policyBoth1103k20 20 20 :=
  ChainAt.cons partBoth1103k20_20_0 (ChainAt.cons partBoth1103k20_20_1 (ChainAt.cons partBoth1103k20_20_2 (ChainAt.cons partBoth1103k20_20_3 (ChainAt.cons partBoth1103k20_20_4 (ChainAt.cons partBoth1103k20_20_5 (ChainAt.cons partBoth1103k20_20_6 (ChainAt.cons partBoth1103k20_20_7 (ChainAt.cons partBoth1103k20_20_8 (ChainAt.cons partBoth1103k20_20_9 (ChainAt.cons partBoth1103k20_20_10 (ChainAt.cons partBoth1103k20_20_11 (ChainAt.cons partBoth1103k20_20_12 (ChainAt.cons partBoth1103k20_20_13 (ChainAt.cons partBoth1103k20_20_14 (ChainAt.cons partBoth1103k20_20_15 (ChainAt.cons partBoth1103k20_20_16 (ChainAt.cons partBoth1103k20_20_17 (ChainAt.cons partBoth1103k20_20_18 (ChainAt.cons partBoth1103k20_20_19 (ChainAt.cons partBoth1103k20_20_20 (ChainAt.cons partBoth1103k20_20_21 (ChainAt.cons partBoth1103k20_20_22 (ChainAt.cons partBoth1103k20_20_23 (ChainAt.cons partBoth1103k20_20_24 (ChainAt.cons partBoth1103k20_20_25 (ChainAt.cons partBoth1103k20_20_26 (ChainAt.cons partBoth1103k20_20_27 (ChainAt.cons partBoth1103k20_20_28 (ChainAt.cons partBoth1103k20_20_29 (ChainAt.cons partBoth1103k20_20_30 (ChainAt.cons partBoth1103k20_20_31 (ChainAt.cons partBoth1103k20_20_32 (ChainAt.cons partBoth1103k20_20_33 (ChainAt.endAt partBoth1103k20_20_34))))))))))))))))))))))))))))))))))

theorem tableBoth1103k20 : Table policyBoth1103k20 20 20 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1103k20_20⟩

end Conjectures.Erdos272.ShortBound.Ascent

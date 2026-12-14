module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1107 through 1114 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1107k21 : Mid.Policy := ⟨1107, 1114, 7, 5, 9269, 96305, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1107k21 : WorstPoint.checkGains 21 51120 1107 8 = true := by decide +kernel

private theorem partBoth1107k21_21_0 : entry policyBoth1107k21 21 21 254000 158462 2 1 = true := by decide +kernel

private theorem partBoth1107k21_21_1 : entry policyBoth1107k21 21 21 158462 112898 3 1 = true := by decide +kernel

private theorem partBoth1107k21_21_2 : entry policyBoth1107k21 21 21 112898 82675 4 1 = true := by decide +kernel

private theorem partBoth1107k21_21_3 : entry policyBoth1107k21 21 21 82675 67359 4 1 = true := by decide +kernel

private theorem partBoth1107k21_21_4 : entry policyBoth1107k21 21 21 67359 56922 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_5 : entry policyBoth1107k21 21 21 56922 50707 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_6 : entry policyBoth1107k21 21 21 50707 46696 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_7 : entry policyBoth1107k21 21 21 46696 44171 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_8 : entry policyBoth1107k21 21 21 44171 42598 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_9 : entry policyBoth1107k21 21 21 42598 41506 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_10 : entry policyBoth1107k21 21 21 41506 40794 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_11 : entry policyBoth1107k21 21 21 40794 40245 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_12 : entry policyBoth1107k21 21 21 40245 39905 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_13 : entry policyBoth1107k21 21 21 39905 39704 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_14 : entry policyBoth1107k21 21 21 39704 39584 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_15 : entry policyBoth1107k21 21 21 39584 39495 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_16 : entry policyBoth1107k21 21 21 39495 39451 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_17 : entry policyBoth1107k21 21 21 39451 39423 5 1 = true := by decide +kernel

private theorem partBoth1107k21_21_18 : entry policyBoth1107k21 21 21 39423 39377 5 0 = true := by decide +kernel

private theorem partBoth1107k21_21_19 : entry policyBoth1107k21 21 21 39377 39299 5 0 = true := by decide +kernel

private theorem partBoth1107k21_21_20 : entry policyBoth1107k21 21 21 39299 39165 5 0 = true := by decide +kernel

private theorem partBoth1107k21_21_21 : entry policyBoth1107k21 21 21 39165 38910 5 0 = true := by decide +kernel

private theorem partBoth1107k21_21_22 : entry policyBoth1107k21 21 21 38910 38436 5 0 = true := by decide +kernel

private theorem partBoth1107k21_21_23 : entry policyBoth1107k21 21 21 38436 37441 5 0 = true := by decide +kernel

private theorem partBoth1107k21_21_24 : entry policyBoth1107k21 21 21 37441 35609 5 0 = true := by decide +kernel

private theorem partBoth1107k21_21_25 : entry policyBoth1107k21 21 21 35609 32082 5 0 = true := by decide +kernel

private theorem partBoth1107k21_21_26 : entry policyBoth1107k21 21 21 32082 26599 4 0 = true := by decide +kernel

private theorem partBoth1107k21_21_27 : entry policyBoth1107k21 21 21 26599 14515 4 0 = true := by decide +kernel

private theorem partBoth1107k21_21_28 : entry policyBoth1107k21 21 21 14515 7021 2 0 = true := by decide +kernel

private theorem partBoth1107k21_21_29 : entry policyBoth1107k21 21 21 7021 0 2 0 = true := by decide +kernel

theorem cBoth1107k21_21 : Covers policyBoth1107k21 21 21 :=
  ChainAt.cons partBoth1107k21_21_0 (ChainAt.cons partBoth1107k21_21_1 (ChainAt.cons partBoth1107k21_21_2 (ChainAt.cons partBoth1107k21_21_3 (ChainAt.cons partBoth1107k21_21_4 (ChainAt.cons partBoth1107k21_21_5 (ChainAt.cons partBoth1107k21_21_6 (ChainAt.cons partBoth1107k21_21_7 (ChainAt.cons partBoth1107k21_21_8 (ChainAt.cons partBoth1107k21_21_9 (ChainAt.cons partBoth1107k21_21_10 (ChainAt.cons partBoth1107k21_21_11 (ChainAt.cons partBoth1107k21_21_12 (ChainAt.cons partBoth1107k21_21_13 (ChainAt.cons partBoth1107k21_21_14 (ChainAt.cons partBoth1107k21_21_15 (ChainAt.cons partBoth1107k21_21_16 (ChainAt.cons partBoth1107k21_21_17 (ChainAt.cons partBoth1107k21_21_18 (ChainAt.cons partBoth1107k21_21_19 (ChainAt.cons partBoth1107k21_21_20 (ChainAt.cons partBoth1107k21_21_21 (ChainAt.cons partBoth1107k21_21_22 (ChainAt.cons partBoth1107k21_21_23 (ChainAt.cons partBoth1107k21_21_24 (ChainAt.cons partBoth1107k21_21_25 (ChainAt.cons partBoth1107k21_21_26 (ChainAt.cons partBoth1107k21_21_27 (ChainAt.cons partBoth1107k21_21_28 (ChainAt.endAt partBoth1107k21_21_29)))))))))))))))))))))))))))))

theorem tableBoth1107k21 : Table policyBoth1107k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1107k21_21⟩

end Conjectures.Erdos272.ShortBound.Ascent

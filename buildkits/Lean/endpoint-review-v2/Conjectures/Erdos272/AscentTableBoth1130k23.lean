module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1130 through 1169 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1130k23 : Mid.Policy := ⟨1130, 1169, 7, 5, 9445, 96707, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1130k23 : WorstPoint.checkGains 23 55268 1130 40 = true := by decide +kernel

private theorem partBoth1130k23_23_0 : entry policyBoth1130k23 23 23 254000 186996 2 1 = true := by decide +kernel

private theorem partBoth1130k23_23_1 : entry policyBoth1130k23 23 23 186996 135097 3 1 = true := by decide +kernel

private theorem partBoth1130k23_23_2 : entry policyBoth1130k23 23 23 135097 108653 4 1 = true := by decide +kernel

private theorem partBoth1130k23_23_3 : entry policyBoth1130k23 23 23 108653 88472 4 1 = true := by decide +kernel

private theorem partBoth1130k23_23_4 : entry policyBoth1130k23 23 23 88472 72994 5 1 = true := by decide +kernel

private theorem partBoth1130k23_23_5 : entry policyBoth1130k23 23 23 72994 65715 5 1 = true := by decide +kernel

private theorem partBoth1130k23_23_6 : entry policyBoth1130k23 23 23 65715 61911 5 1 = true := by decide +kernel

private theorem partBoth1130k23_23_7 : entry policyBoth1130k23 23 23 61911 59879 5 1 = true := by decide +kernel

private theorem partBoth1130k23_23_8 : entry policyBoth1130k23 23 23 59879 58792 5 1 = true := by decide +kernel

private theorem partBoth1130k23_23_9 : entry policyBoth1130k23 23 23 58792 57364 5 0 = true := by decide +kernel

private theorem partBoth1130k23_23_10 : entry policyBoth1130k23 23 23 57364 55024 5 0 = true := by decide +kernel

private theorem partBoth1130k23_23_11 : entry policyBoth1130k23 23 23 55024 51389 5 0 = true := by decide +kernel

private theorem partBoth1130k23_23_12 : entry policyBoth1130k23 23 23 51389 45607 5 0 = true := by decide +kernel

private theorem partBoth1130k23_23_13 : entry policyBoth1130k23 23 23 45607 36129 5 0 = true := by decide +kernel

private theorem partBoth1130k23_23_14 : entry policyBoth1130k23 23 23 36129 22625 4 0 = true := by decide +kernel

private theorem partBoth1130k23_23_15 : entry policyBoth1130k23 23 23 22625 3189 3 0 = true := by decide +kernel

private theorem partBoth1130k23_23_16 : entry policyBoth1130k23 23 23 3189 0 1 1 = true := by decide +kernel

theorem cBoth1130k23_23 : Covers policyBoth1130k23 23 23 :=
  ChainAt.cons partBoth1130k23_23_0 (ChainAt.cons partBoth1130k23_23_1 (ChainAt.cons partBoth1130k23_23_2 (ChainAt.cons partBoth1130k23_23_3 (ChainAt.cons partBoth1130k23_23_4 (ChainAt.cons partBoth1130k23_23_5 (ChainAt.cons partBoth1130k23_23_6 (ChainAt.cons partBoth1130k23_23_7 (ChainAt.cons partBoth1130k23_23_8 (ChainAt.cons partBoth1130k23_23_9 (ChainAt.cons partBoth1130k23_23_10 (ChainAt.cons partBoth1130k23_23_11 (ChainAt.cons partBoth1130k23_23_12 (ChainAt.cons partBoth1130k23_23_13 (ChainAt.cons partBoth1130k23_23_14 (ChainAt.cons partBoth1130k23_23_15 (ChainAt.endAt partBoth1130k23_23_16))))))))))))))))

theorem tableBoth1130k23 : Table policyBoth1130k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1130k23_23⟩

end Conjectures.Erdos272.ShortBound.Ascent

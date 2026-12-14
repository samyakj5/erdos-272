module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1170 through 1199 with witness sizes from 23 to 23. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1170k23 : Mid.Policy := ⟨1170, 1199, 7, 5, 9126, 96511, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1170k23 : WorstPoint.checkGains 23 55615 1170 30 = true := by decide +kernel

private theorem partBoth1170k23_23_0 : entry policyBoth1170k23 23 23 254000 179386 2 1 = true := by decide +kernel

private theorem partBoth1170k23_23_1 : entry policyBoth1170k23 23 23 179386 125722 3 1 = true := by decide +kernel

private theorem partBoth1170k23_23_2 : entry policyBoth1170k23 23 23 125722 102474 4 1 = true := by decide +kernel

private theorem partBoth1170k23_23_3 : entry policyBoth1170k23 23 23 102474 81314 4 1 = true := by decide +kernel

private theorem partBoth1170k23_23_4 : entry policyBoth1170k23 23 23 81314 65617 5 1 = true := by decide +kernel

private theorem partBoth1170k23_23_5 : entry policyBoth1170k23 23 23 65617 57960 5 1 = true := by decide +kernel

private theorem partBoth1170k23_23_6 : entry policyBoth1170k23 23 23 57960 53743 5 1 = true := by decide +kernel

private theorem partBoth1170k23_23_7 : entry policyBoth1170k23 23 23 53743 49611 5 0 = true := by decide +kernel

private theorem partBoth1170k23_23_8 : entry policyBoth1170k23 23 23 49611 42883 5 0 = true := by decide +kernel

private theorem partBoth1170k23_23_9 : entry policyBoth1170k23 23 23 42883 31733 5 0 = true := by decide +kernel

private theorem partBoth1170k23_23_10 : entry policyBoth1170k23 23 23 31733 14529 4 0 = true := by decide +kernel

private theorem partBoth1170k23_23_11 : entry policyBoth1170k23 23 23 14529 0 2 0 = true := by decide +kernel

theorem cBoth1170k23_23 : Covers policyBoth1170k23 23 23 :=
  ChainAt.cons partBoth1170k23_23_0 (ChainAt.cons partBoth1170k23_23_1 (ChainAt.cons partBoth1170k23_23_2 (ChainAt.cons partBoth1170k23_23_3 (ChainAt.cons partBoth1170k23_23_4 (ChainAt.cons partBoth1170k23_23_5 (ChainAt.cons partBoth1170k23_23_6 (ChainAt.cons partBoth1170k23_23_7 (ChainAt.cons partBoth1170k23_23_8 (ChainAt.cons partBoth1170k23_23_9 (ChainAt.cons partBoth1170k23_23_10 (ChainAt.endAt partBoth1170k23_23_11)))))))))))

theorem tableBoth1170k23 : Table policyBoth1170k23 23 23 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1170k23_23⟩

end Conjectures.Erdos272.ShortBound.Ascent

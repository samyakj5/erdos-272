module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1190 through 1199 with witness sizes from 17 to 17. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1190k17 : Mid.Policy := ⟨1190, 1199, 7, 5, 8133, 93869, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1190k17 : WorstPoint.checkGains 17 42944 1190 10 = true := by decide +kernel

private theorem partBoth1190k17_17_0 : entry policyBoth1190k17 17 17 254000 140585 1 2 = true := by decide +kernel

private theorem partBoth1190k17_17_1 : entry policyBoth1190k17 17 17 140585 109902 2 4 = true := by decide +kernel

private theorem partBoth1190k17_17_2 : entry policyBoth1190k17 17 17 109902 100231 2 4 = true := by decide +kernel

private theorem partBoth1190k17_17_3 : entry policyBoth1190k17 17 17 100231 95045 3 4 = true := by decide +kernel

private theorem partBoth1190k17_17_4 : entry policyBoth1190k17 17 17 95045 76467 3 6 = true := by decide +kernel

private theorem partBoth1190k17_17_5 : entry policyBoth1190k17 17 17 76467 71190 3 6 = true := by decide +kernel

private theorem partBoth1190k17_17_6 : entry policyBoth1190k17 17 17 71190 60359 3 9 = true := by decide +kernel

private theorem partBoth1190k17_17_7 : entry policyBoth1190k17 17 17 60359 56089 3 9 = true := by decide +kernel

private theorem partBoth1190k17_17_8 : entry policyBoth1190k17 17 17 56089 47631 3 21 = true := by decide +kernel

private theorem partBoth1190k17_17_9 : entry policyBoth1190k17 17 17 47631 42020 3 21 = true := by decide +kernel

private theorem partBoth1190k17_17_10 : entry policyBoth1190k17 17 17 42020 37110 3 32 = true := by decide +kernel

private theorem partBoth1190k17_17_11 : entry policyBoth1190k17 17 17 37110 34767 3 32 = true := by decide +kernel

private theorem partBoth1190k17_17_12 : entry policyBoth1190k17 17 17 34767 31310 4 32 = true := by decide +kernel

private theorem partBoth1190k17_17_13 : entry policyBoth1190k17 17 17 31310 28627 4 32 = true := by decide +kernel

private theorem partBoth1190k17_17_14 : entry policyBoth1190k17 17 17 28627 26741 4 32 = true := by decide +kernel

private theorem partBoth1190k17_17_15 : entry policyBoth1190k17 17 17 26741 24789 4 32 = true := by decide +kernel

private theorem partBoth1190k17_17_16 : entry policyBoth1190k17 17 17 24789 23415 4 32 = true := by decide +kernel

private theorem partBoth1190k17_17_17 : entry policyBoth1190k17 17 17 23415 21277 4 32 = true := by decide +kernel

private theorem partBoth1190k17_17_18 : entry policyBoth1190k17 17 17 21277 18363 4 32 = true := by decide +kernel

private theorem partBoth1190k17_17_19 : entry policyBoth1190k17 17 17 18363 14527 4 32 = true := by decide +kernel

private theorem partBoth1190k17_17_20 : entry policyBoth1190k17 17 17 14527 11135 4 32 = true := by decide +kernel

private theorem partBoth1190k17_17_21 : entry policyBoth1190k17 17 17 11135 6838 4 21 = true := by decide +kernel

private theorem partBoth1190k17_17_22 : entry policyBoth1190k17 17 17 6838 40 3 14 = true := by decide +kernel

private theorem partBoth1190k17_17_23 : entry policyBoth1190k17 17 17 40 0 1 2 = true := by decide +kernel

theorem cBoth1190k17_17 : Covers policyBoth1190k17 17 17 :=
  ChainAt.cons partBoth1190k17_17_0 (ChainAt.cons partBoth1190k17_17_1 (ChainAt.cons partBoth1190k17_17_2 (ChainAt.cons partBoth1190k17_17_3 (ChainAt.cons partBoth1190k17_17_4 (ChainAt.cons partBoth1190k17_17_5 (ChainAt.cons partBoth1190k17_17_6 (ChainAt.cons partBoth1190k17_17_7 (ChainAt.cons partBoth1190k17_17_8 (ChainAt.cons partBoth1190k17_17_9 (ChainAt.cons partBoth1190k17_17_10 (ChainAt.cons partBoth1190k17_17_11 (ChainAt.cons partBoth1190k17_17_12 (ChainAt.cons partBoth1190k17_17_13 (ChainAt.cons partBoth1190k17_17_14 (ChainAt.cons partBoth1190k17_17_15 (ChainAt.cons partBoth1190k17_17_16 (ChainAt.cons partBoth1190k17_17_17 (ChainAt.cons partBoth1190k17_17_18 (ChainAt.cons partBoth1190k17_17_19 (ChainAt.cons partBoth1190k17_17_20 (ChainAt.cons partBoth1190k17_17_21 (ChainAt.cons partBoth1190k17_17_22 (ChainAt.endAt partBoth1190k17_17_23)))))))))))))))))))))))

theorem tableBoth1190k17 : Table policyBoth1190k17 17 17 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1190k17_17⟩

end Conjectures.Erdos272.ShortBound.Ascent

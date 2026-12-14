module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1100 through 1100 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1100k21 : Mid.Policy := ⟨1100, 1100, 7, 5, 9294, 96740, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1100k21 : WorstPoint.checkGains 21 52457 1100 1 = true := by decide +kernel

private theorem partBoth1100k21_21_0 : entry policyBoth1100k21 21 21 254000 159260 2 1 = true := by decide +kernel

private theorem partBoth1100k21_21_1 : entry policyBoth1100k21 21 21 159260 113289 3 1 = true := by decide +kernel

private theorem partBoth1100k21_21_2 : entry policyBoth1100k21 21 21 113289 82727 4 1 = true := by decide +kernel

private theorem partBoth1100k21_21_3 : entry policyBoth1100k21 21 21 82727 67530 4 1 = true := by decide +kernel

private theorem partBoth1100k21_21_4 : entry policyBoth1100k21 21 21 67530 57023 5 1 = true := by decide +kernel

private theorem partBoth1100k21_21_5 : entry policyBoth1100k21 21 21 57023 50746 5 1 = true := by decide +kernel

private theorem partBoth1100k21_21_6 : entry policyBoth1100k21 21 21 50746 46735 5 1 = true := by decide +kernel

private theorem partBoth1100k21_21_7 : entry policyBoth1100k21 21 21 46735 44221 5 1 = true := by decide +kernel

private theorem partBoth1100k21_21_8 : entry policyBoth1100k21 21 21 44221 42664 5 1 = true := by decide +kernel

private theorem partBoth1100k21_21_9 : entry policyBoth1100k21 21 21 42664 41571 5 1 = true := by decide +kernel

private theorem partBoth1100k21_21_10 : entry policyBoth1100k21 21 21 41571 40732 5 1 = true := by decide +kernel

private theorem partBoth1100k21_21_11 : entry policyBoth1100k21 21 21 40732 40221 5 1 = true := by decide +kernel

private theorem partBoth1100k21_21_12 : entry policyBoth1100k21 21 21 40221 39781 5 0 = true := by decide +kernel

private theorem partBoth1100k21_21_13 : entry policyBoth1100k21 21 21 39781 38977 5 0 = true := by decide +kernel

private theorem partBoth1100k21_21_14 : entry policyBoth1100k21 21 21 38977 37400 5 0 = true := by decide +kernel

private theorem partBoth1100k21_21_15 : entry policyBoth1100k21 21 21 37400 34490 5 0 = true := by decide +kernel

private theorem partBoth1100k21_21_16 : entry policyBoth1100k21 21 21 34490 30414 4 0 = true := by decide +kernel

private theorem partBoth1100k21_21_17 : entry policyBoth1100k21 21 21 30414 21903 4 0 = true := by decide +kernel

private theorem partBoth1100k21_21_18 : entry policyBoth1100k21 21 21 21903 2527 4 0 = true := by decide +kernel

private theorem partBoth1100k21_21_19 : entry policyBoth1100k21 21 21 2527 0 1 1 = true := by decide +kernel

theorem cBoth1100k21_21 : Covers policyBoth1100k21 21 21 :=
  ChainAt.cons partBoth1100k21_21_0 (ChainAt.cons partBoth1100k21_21_1 (ChainAt.cons partBoth1100k21_21_2 (ChainAt.cons partBoth1100k21_21_3 (ChainAt.cons partBoth1100k21_21_4 (ChainAt.cons partBoth1100k21_21_5 (ChainAt.cons partBoth1100k21_21_6 (ChainAt.cons partBoth1100k21_21_7 (ChainAt.cons partBoth1100k21_21_8 (ChainAt.cons partBoth1100k21_21_9 (ChainAt.cons partBoth1100k21_21_10 (ChainAt.cons partBoth1100k21_21_11 (ChainAt.cons partBoth1100k21_21_12 (ChainAt.cons partBoth1100k21_21_13 (ChainAt.cons partBoth1100k21_21_14 (ChainAt.cons partBoth1100k21_21_15 (ChainAt.cons partBoth1100k21_21_16 (ChainAt.cons partBoth1100k21_21_17 (ChainAt.cons partBoth1100k21_21_18 (ChainAt.endAt partBoth1100k21_21_19)))))))))))))))))))

theorem tableBoth1100k21 : Table policyBoth1100k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1100k21_21⟩

end Conjectures.Erdos272.ShortBound.Ascent

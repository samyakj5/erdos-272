module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1110 through 1129 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1110k22 : Mid.Policy := ⟨1110, 1129, 7, 5, 9290, 96590, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1110k22 : WorstPoint.checkGains 22 53027 1110 20 = true := by decide +kernel

private theorem partBoth1110k22_22_0 : entry policyBoth1110k22 22 22 254000 172853 2 1 = true := by decide +kernel

private theorem partBoth1110k22_22_1 : entry policyBoth1110k22 22 22 172853 123118 3 1 = true := by decide +kernel

private theorem partBoth1110k22_22_2 : entry policyBoth1110k22 22 22 123118 94458 4 1 = true := by decide +kernel

private theorem partBoth1110k22_22_3 : entry policyBoth1110k22 22 22 94458 77904 4 1 = true := by decide +kernel

private theorem partBoth1110k22_22_4 : entry policyBoth1110k22 22 22 77904 65517 5 1 = true := by decide +kernel

private theorem partBoth1110k22_22_5 : entry policyBoth1110k22 22 22 65517 59005 5 1 = true := by decide +kernel

private theorem partBoth1110k22_22_6 : entry policyBoth1110k22 22 22 59005 55164 5 1 = true := by decide +kernel

private theorem partBoth1110k22_22_7 : entry policyBoth1110k22 22 22 55164 53042 5 1 = true := by decide +kernel

private theorem partBoth1110k22_22_8 : entry policyBoth1110k22 22 22 53042 51669 5 1 = true := by decide +kernel

private theorem partBoth1110k22_22_9 : entry policyBoth1110k22 22 22 51669 50960 5 1 = true := by decide +kernel

private theorem partBoth1110k22_22_10 : entry policyBoth1110k22 22 22 50960 50575 5 1 = true := by decide +kernel

private theorem partBoth1110k22_22_11 : entry policyBoth1110k22 22 22 50575 50230 5 1 = true := by decide +kernel

private theorem partBoth1110k22_22_12 : entry policyBoth1110k22 22 22 50230 49972 5 1 = true := by decide +kernel

private theorem partBoth1110k22_22_13 : entry policyBoth1110k22 22 22 49972 49630 5 0 = true := by decide +kernel

private theorem partBoth1110k22_22_14 : entry policyBoth1110k22 22 22 49630 49032 5 0 = true := by decide +kernel

private theorem partBoth1110k22_22_15 : entry policyBoth1110k22 22 22 49032 47985 5 0 = true := by decide +kernel

private theorem partBoth1110k22_22_16 : entry policyBoth1110k22 22 22 47985 46265 5 0 = true := by decide +kernel

private theorem partBoth1110k22_22_17 : entry policyBoth1110k22 22 22 46265 43313 5 0 = true := by decide +kernel

private theorem partBoth1110k22_22_18 : entry policyBoth1110k22 22 22 43313 38177 5 0 = true := by decide +kernel

private theorem partBoth1110k22_22_19 : entry policyBoth1110k22 22 22 38177 31365 4 0 = true := by decide +kernel

private theorem partBoth1110k22_22_20 : entry policyBoth1110k22 22 22 31365 17987 4 0 = true := by decide +kernel

private theorem partBoth1110k22_22_21 : entry policyBoth1110k22 22 22 17987 0 3 0 = true := by decide +kernel

theorem cBoth1110k22_22 : Covers policyBoth1110k22 22 22 :=
  ChainAt.cons partBoth1110k22_22_0 (ChainAt.cons partBoth1110k22_22_1 (ChainAt.cons partBoth1110k22_22_2 (ChainAt.cons partBoth1110k22_22_3 (ChainAt.cons partBoth1110k22_22_4 (ChainAt.cons partBoth1110k22_22_5 (ChainAt.cons partBoth1110k22_22_6 (ChainAt.cons partBoth1110k22_22_7 (ChainAt.cons partBoth1110k22_22_8 (ChainAt.cons partBoth1110k22_22_9 (ChainAt.cons partBoth1110k22_22_10 (ChainAt.cons partBoth1110k22_22_11 (ChainAt.cons partBoth1110k22_22_12 (ChainAt.cons partBoth1110k22_22_13 (ChainAt.cons partBoth1110k22_22_14 (ChainAt.cons partBoth1110k22_22_15 (ChainAt.cons partBoth1110k22_22_16 (ChainAt.cons partBoth1110k22_22_17 (ChainAt.cons partBoth1110k22_22_18 (ChainAt.cons partBoth1110k22_22_19 (ChainAt.cons partBoth1110k22_22_20 (ChainAt.endAt partBoth1110k22_22_21)))))))))))))))))))))

theorem tableBoth1110k22 : Table policyBoth1110k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1110k22_22⟩

end Conjectures.Erdos272.ShortBound.Ascent

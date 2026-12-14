module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 690 through 713 with witness sizes from 26 to 26. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyHazel690k26 : Mid.Policy := ⟨690, 713, 8, 5, 11418, 95000, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partHazel690k26_26_0 : entry policyHazel690k26 26 26 254000 156539 2 1 = true := by decide +kernel

private theorem partHazel690k26_26_1 : entry policyHazel690k26 26 26 156539 124941 3 1 = true := by decide +kernel

private theorem partHazel690k26_26_2 : entry policyHazel690k26 26 26 124941 105962 4 1 = true := by decide +kernel

private theorem partHazel690k26_26_3 : entry policyHazel690k26 26 26 105962 86262 4 998 = true := by decide +kernel

private theorem partHazel690k26_26_4 : entry policyHazel690k26 26 26 86262 75060 5 998 = true := by decide +kernel

private theorem partHazel690k26_26_5 : entry policyHazel690k26 26 26 75060 70445 5 998 = true := by decide +kernel

private theorem partHazel690k26_26_6 : entry policyHazel690k26 26 26 70445 68535 5 998 = true := by decide +kernel

private theorem partHazel690k26_26_7 : entry policyHazel690k26 26 26 68535 67903 5 998 = true := by decide +kernel

private theorem partHazel690k26_26_8 : entry policyHazel690k26 26 26 67903 67186 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_9 : entry policyHazel690k26 26 26 67186 66476 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_10 : entry policyHazel690k26 26 26 66476 65746 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_11 : entry policyHazel690k26 26 26 65746 64878 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_12 : entry policyHazel690k26 26 26 64878 63992 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_13 : entry policyHazel690k26 26 26 63992 63060 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_14 : entry policyHazel690k26 26 26 63060 62080 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_15 : entry policyHazel690k26 26 26 62080 60899 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_16 : entry policyHazel690k26 26 26 60899 59667 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_17 : entry policyHazel690k26 26 26 59667 58359 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_18 : entry policyHazel690k26 26 26 58359 56835 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_19 : entry policyHazel690k26 26 26 56835 55197 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_20 : entry policyHazel690k26 26 26 55197 53219 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_21 : entry policyHazel690k26 26 26 53219 51082 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_22 : entry policyHazel690k26 26 26 51082 48821 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_23 : entry policyHazel690k26 26 26 48821 45759 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_24 : entry policyHazel690k26 26 26 45759 42289 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_25 : entry policyHazel690k26 26 26 42289 37891 5 0 = true := by decide +kernel

private theorem partHazel690k26_26_26 : entry policyHazel690k26 26 26 37891 33045 4 0 = true := by decide +kernel

private theorem partHazel690k26_26_27 : entry policyHazel690k26 26 26 33045 26109 4 0 = true := by decide +kernel

private theorem partHazel690k26_26_28 : entry policyHazel690k26 26 26 26109 16074 4 0 = true := by decide +kernel

private theorem partHazel690k26_26_29 : entry policyHazel690k26 26 26 16074 2845 3 0 = true := by decide +kernel

private theorem partHazel690k26_26_30 : entry policyHazel690k26 26 26 2845 0 1 1 = true := by decide +kernel

theorem cHazel690k26_26 : Covers policyHazel690k26 26 26 :=
  ChainAt.cons partHazel690k26_26_0 (ChainAt.cons partHazel690k26_26_1 (ChainAt.cons partHazel690k26_26_2 (ChainAt.cons partHazel690k26_26_3 (ChainAt.cons partHazel690k26_26_4 (ChainAt.cons partHazel690k26_26_5 (ChainAt.cons partHazel690k26_26_6 (ChainAt.cons partHazel690k26_26_7 (ChainAt.cons partHazel690k26_26_8 (ChainAt.cons partHazel690k26_26_9 (ChainAt.cons partHazel690k26_26_10 (ChainAt.cons partHazel690k26_26_11 (ChainAt.cons partHazel690k26_26_12 (ChainAt.cons partHazel690k26_26_13 (ChainAt.cons partHazel690k26_26_14 (ChainAt.cons partHazel690k26_26_15 (ChainAt.cons partHazel690k26_26_16 (ChainAt.cons partHazel690k26_26_17 (ChainAt.cons partHazel690k26_26_18 (ChainAt.cons partHazel690k26_26_19 (ChainAt.cons partHazel690k26_26_20 (ChainAt.cons partHazel690k26_26_21 (ChainAt.cons partHazel690k26_26_22 (ChainAt.cons partHazel690k26_26_23 (ChainAt.cons partHazel690k26_26_24 (ChainAt.cons partHazel690k26_26_25 (ChainAt.cons partHazel690k26_26_26 (ChainAt.cons partHazel690k26_26_27 (ChainAt.cons partHazel690k26_26_28 (ChainAt.cons partHazel690k26_26_29 (ChainAt.endAt partHazel690k26_26_30))))))))))))))))))))))))))))))

theorem tableHazel690k26 : Table policyHazel690k26 26 26 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cHazel690k26_26⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

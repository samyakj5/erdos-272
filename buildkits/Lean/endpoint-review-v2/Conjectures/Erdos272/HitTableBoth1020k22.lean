module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1020 through 1055 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1020k22 : Mid.Policy := ⟨1020, 1055, 8, 5, 7132, 96980, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1020k22 : WorstPoint.checkGains 22 51539 1020 36 = true := by decide +kernel

private theorem partBoth1020k22_22_0 : entry policyBoth1020k22 22 22 254000 195204 2 1 = true := by decide +kernel

private theorem partBoth1020k22_22_1 : entry policyBoth1020k22 22 22 195204 143697 3 1 = true := by decide +kernel

private theorem partBoth1020k22_22_2 : entry policyBoth1020k22 22 22 143697 118677 4 1 = true := by decide +kernel

private theorem partBoth1020k22_22_3 : entry policyBoth1020k22 22 22 118677 104439 4 1 = true := by decide +kernel

private theorem partBoth1020k22_22_4 : entry policyBoth1020k22 22 22 104439 83768 5 999 = true := by decide +kernel

private theorem partBoth1020k22_22_5 : entry policyBoth1020k22 22 22 83768 74104 5 999 = true := by decide +kernel

private theorem partBoth1020k22_22_6 : entry policyBoth1020k22 22 22 74104 69268 5 999 = true := by decide +kernel

private theorem partBoth1020k22_22_7 : entry policyBoth1020k22 22 22 69268 66599 5 999 = true := by decide +kernel

private theorem partBoth1020k22_22_8 : entry policyBoth1020k22 22 22 66599 64025 6 999 = true := by decide +kernel

private theorem partBoth1020k22_22_9 : entry policyBoth1020k22 22 22 64025 62508 6 999 = true := by decide +kernel

private theorem partBoth1020k22_22_10 : entry policyBoth1020k22 22 22 62508 61338 6 999 = true := by decide +kernel

private theorem partBoth1020k22_22_11 : entry policyBoth1020k22 22 22 61338 60676 6 999 = true := by decide +kernel

private theorem partBoth1020k22_22_12 : entry policyBoth1020k22 22 22 60676 60272 6 999 = true := by decide +kernel

private theorem partBoth1020k22_22_13 : entry policyBoth1020k22 22 22 60272 60036 6 999 = true := by decide +kernel

private theorem partBoth1020k22_22_14 : entry policyBoth1020k22 22 22 60036 59850 5 0 = true := by decide +kernel

private theorem partBoth1020k22_22_15 : entry policyBoth1020k22 22 22 59850 59523 5 0 = true := by decide +kernel

private theorem partBoth1020k22_22_16 : entry policyBoth1020k22 22 22 59523 59017 5 0 = true := by decide +kernel

private theorem partBoth1020k22_22_17 : entry policyBoth1020k22 22 22 59017 58257 5 0 = true := by decide +kernel

private theorem partBoth1020k22_22_18 : entry policyBoth1020k22 22 22 58257 57011 5 0 = true := by decide +kernel

private theorem partBoth1020k22_22_19 : entry policyBoth1020k22 22 22 57011 54983 5 0 = true := by decide +kernel

private theorem partBoth1020k22_22_20 : entry policyBoth1020k22 22 22 54983 51872 5 0 = true := by decide +kernel

private theorem partBoth1020k22_22_21 : entry policyBoth1020k22 22 22 51872 46705 5 0 = true := by decide +kernel

private theorem partBoth1020k22_22_22 : entry policyBoth1020k22 22 22 46705 38175 5 0 = true := by decide +kernel

private theorem partBoth1020k22_22_23 : entry policyBoth1020k22 22 22 38175 25569 4 0 = true := by decide +kernel

private theorem partBoth1020k22_22_24 : entry policyBoth1020k22 22 22 25569 8409 3 0 = true := by decide +kernel

private theorem partBoth1020k22_22_25 : entry policyBoth1020k22 22 22 8409 0 2 0 = true := by decide +kernel

theorem cBoth1020k22_22 : Covers policyBoth1020k22 22 22 :=
  ChainAt.cons partBoth1020k22_22_0 (ChainAt.cons partBoth1020k22_22_1 (ChainAt.cons partBoth1020k22_22_2 (ChainAt.cons partBoth1020k22_22_3 (ChainAt.cons partBoth1020k22_22_4 (ChainAt.cons partBoth1020k22_22_5 (ChainAt.cons partBoth1020k22_22_6 (ChainAt.cons partBoth1020k22_22_7 (ChainAt.cons partBoth1020k22_22_8 (ChainAt.cons partBoth1020k22_22_9 (ChainAt.cons partBoth1020k22_22_10 (ChainAt.cons partBoth1020k22_22_11 (ChainAt.cons partBoth1020k22_22_12 (ChainAt.cons partBoth1020k22_22_13 (ChainAt.cons partBoth1020k22_22_14 (ChainAt.cons partBoth1020k22_22_15 (ChainAt.cons partBoth1020k22_22_16 (ChainAt.cons partBoth1020k22_22_17 (ChainAt.cons partBoth1020k22_22_18 (ChainAt.cons partBoth1020k22_22_19 (ChainAt.cons partBoth1020k22_22_20 (ChainAt.cons partBoth1020k22_22_21 (ChainAt.cons partBoth1020k22_22_22 (ChainAt.cons partBoth1020k22_22_23 (ChainAt.cons partBoth1020k22_22_24 (ChainAt.endAt partBoth1020k22_22_25)))))))))))))))))))))))))

theorem tableBoth1020k22 : Table policyBoth1020k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1020k22_22⟩

end Conjectures.Erdos272.ShortBound.HitCheck

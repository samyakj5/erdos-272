module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1019 with witness sizes from 22 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k22 : Mid.Policy := ⟨1000, 1019, 8, 5, 7228, 97249, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k22 : WorstPoint.checkGains 22 51053 1000 20 = true := by decide +kernel

private theorem partBoth1000k22_22_0 : entry policyBoth1000k22 22 22 254000 199602 2 1 = true := by decide +kernel

private theorem partBoth1000k22_22_1 : entry policyBoth1000k22 22 22 199602 145290 3 1 = true := by decide +kernel

private theorem partBoth1000k22_22_2 : entry policyBoth1000k22 22 22 145290 119922 4 1 = true := by decide +kernel

private theorem partBoth1000k22_22_3 : entry policyBoth1000k22 22 22 119922 101709 5 1 = true := by decide +kernel

private theorem partBoth1000k22_22_4 : entry policyBoth1000k22 22 22 101709 83703 5 999 = true := by decide +kernel

private theorem partBoth1000k22_22_5 : entry policyBoth1000k22 22 22 83703 75235 5 999 = true := by decide +kernel

private theorem partBoth1000k22_22_6 : entry policyBoth1000k22 22 22 75235 70920 5 999 = true := by decide +kernel

private theorem partBoth1000k22_22_7 : entry policyBoth1000k22 22 22 70920 67766 6 999 = true := by decide +kernel

private theorem partBoth1000k22_22_8 : entry policyBoth1000k22 22 22 67766 65714 6 999 = true := by decide +kernel

private theorem partBoth1000k22_22_9 : entry policyBoth1000k22 22 22 65714 64596 6 999 = true := by decide +kernel

private theorem partBoth1000k22_22_10 : entry policyBoth1000k22 22 22 64596 63676 6 999 = true := by decide +kernel

private theorem partBoth1000k22_22_11 : entry policyBoth1000k22 22 22 63676 62918 5 0 = true := by decide +kernel

private theorem partBoth1000k22_22_12 : entry policyBoth1000k22 22 22 62918 61791 5 0 = true := by decide +kernel

private theorem partBoth1000k22_22_13 : entry policyBoth1000k22 22 22 61791 60028 5 0 = true := by decide +kernel

private theorem partBoth1000k22_22_14 : entry policyBoth1000k22 22 22 60028 57317 5 0 = true := by decide +kernel

private theorem partBoth1000k22_22_15 : entry policyBoth1000k22 22 22 57317 53138 5 0 = true := by decide +kernel

private theorem partBoth1000k22_22_16 : entry policyBoth1000k22 22 22 53138 46416 5 0 = true := by decide +kernel

private theorem partBoth1000k22_22_17 : entry policyBoth1000k22 22 22 46416 38152 4 0 = true := by decide +kernel

private theorem partBoth1000k22_22_18 : entry policyBoth1000k22 22 22 38152 23519 4 0 = true := by decide +kernel

private theorem partBoth1000k22_22_19 : entry policyBoth1000k22 22 22 23519 1381 3 0 = true := by decide +kernel

private theorem partBoth1000k22_22_20 : entry policyBoth1000k22 22 22 1381 0 1 1 = true := by decide +kernel

theorem cBoth1000k22_22 : Covers policyBoth1000k22 22 22 :=
  ChainAt.cons partBoth1000k22_22_0 (ChainAt.cons partBoth1000k22_22_1 (ChainAt.cons partBoth1000k22_22_2 (ChainAt.cons partBoth1000k22_22_3 (ChainAt.cons partBoth1000k22_22_4 (ChainAt.cons partBoth1000k22_22_5 (ChainAt.cons partBoth1000k22_22_6 (ChainAt.cons partBoth1000k22_22_7 (ChainAt.cons partBoth1000k22_22_8 (ChainAt.cons partBoth1000k22_22_9 (ChainAt.cons partBoth1000k22_22_10 (ChainAt.cons partBoth1000k22_22_11 (ChainAt.cons partBoth1000k22_22_12 (ChainAt.cons partBoth1000k22_22_13 (ChainAt.cons partBoth1000k22_22_14 (ChainAt.cons partBoth1000k22_22_15 (ChainAt.cons partBoth1000k22_22_16 (ChainAt.cons partBoth1000k22_22_17 (ChainAt.cons partBoth1000k22_22_18 (ChainAt.cons partBoth1000k22_22_19 (ChainAt.endAt partBoth1000k22_22_20))))))))))))))))))))

theorem tableBoth1000k22 : Table policyBoth1000k22 22 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k22_22⟩

end Conjectures.Erdos272.ShortBound.HitCheck

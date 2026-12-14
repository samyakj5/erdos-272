module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1039 with witness sizes from 19 to 19. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k19 : Mid.Policy := ⟨1000, 1039, 8, 5, 6732, 95545, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k19 : WorstPoint.checkGains 19 44872 1000 40 = true := by decide +kernel

private theorem partBoth1000k19_19_0 : entry policyBoth1000k19 19 19 254000 150281 2 1 = true := by decide +kernel

private theorem partBoth1000k19_19_1 : entry policyBoth1000k19 19 19 150281 115435 3 1 = true := by decide +kernel

private theorem partBoth1000k19_19_2 : entry policyBoth1000k19 19 19 115435 98779 3 1 = true := by decide +kernel

private theorem partBoth1000k19_19_3 : entry policyBoth1000k19 19 19 98779 74433 4 999 = true := by decide +kernel

private theorem partBoth1000k19_19_4 : entry policyBoth1000k19 19 19 74433 62778 4 999 = true := by decide +kernel

private theorem partBoth1000k19_19_5 : entry policyBoth1000k19 19 19 62778 56176 4 999 = true := by decide +kernel

private theorem partBoth1000k19_19_6 : entry policyBoth1000k19 19 19 56176 49710 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_7 : entry policyBoth1000k19 19 19 49710 44849 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_8 : entry policyBoth1000k19 19 19 44849 41264 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_9 : entry policyBoth1000k19 19 19 41264 38500 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_10 : entry policyBoth1000k19 19 19 38500 36311 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_11 : entry policyBoth1000k19 19 19 36311 34376 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_12 : entry policyBoth1000k19 19 19 34376 32959 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_13 : entry policyBoth1000k19 19 19 32959 31539 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_14 : entry policyBoth1000k19 19 19 31539 30284 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_15 : entry policyBoth1000k19 19 19 30284 29351 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_16 : entry policyBoth1000k19 19 19 29351 28272 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_17 : entry policyBoth1000k19 19 19 28272 27407 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_18 : entry policyBoth1000k19 19 19 27407 26241 5 999 = true := by decide +kernel

private theorem partBoth1000k19_19_19 : entry policyBoth1000k19 19 19 26241 24789 4 0 = true := by decide +kernel

private theorem partBoth1000k19_19_20 : entry policyBoth1000k19 19 19 24789 20820 4 0 = true := by decide +kernel

private theorem partBoth1000k19_19_21 : entry policyBoth1000k19 19 19 20820 10164 4 0 = true := by decide +kernel

private theorem partBoth1000k19_19_22 : entry policyBoth1000k19 19 19 10164 0 2 0 = true := by decide +kernel

theorem cBoth1000k19_19 : Covers policyBoth1000k19 19 19 :=
  ChainAt.cons partBoth1000k19_19_0 (ChainAt.cons partBoth1000k19_19_1 (ChainAt.cons partBoth1000k19_19_2 (ChainAt.cons partBoth1000k19_19_3 (ChainAt.cons partBoth1000k19_19_4 (ChainAt.cons partBoth1000k19_19_5 (ChainAt.cons partBoth1000k19_19_6 (ChainAt.cons partBoth1000k19_19_7 (ChainAt.cons partBoth1000k19_19_8 (ChainAt.cons partBoth1000k19_19_9 (ChainAt.cons partBoth1000k19_19_10 (ChainAt.cons partBoth1000k19_19_11 (ChainAt.cons partBoth1000k19_19_12 (ChainAt.cons partBoth1000k19_19_13 (ChainAt.cons partBoth1000k19_19_14 (ChainAt.cons partBoth1000k19_19_15 (ChainAt.cons partBoth1000k19_19_16 (ChainAt.cons partBoth1000k19_19_17 (ChainAt.cons partBoth1000k19_19_18 (ChainAt.cons partBoth1000k19_19_19 (ChainAt.cons partBoth1000k19_19_20 (ChainAt.cons partBoth1000k19_19_21 (ChainAt.endAt partBoth1000k19_19_22))))))))))))))))))))))

theorem tableBoth1000k19 : Table policyBoth1000k19 19 19 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1000k19_19⟩

end Conjectures.Erdos272.ShortBound.HitCheck

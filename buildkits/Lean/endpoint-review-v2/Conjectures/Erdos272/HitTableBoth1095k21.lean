module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1095 through 1099 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1095k21 : Mid.Policy := ⟨1095, 1099, 8, 5, 6476, 96487, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1095k21 : WorstPoint.checkGains 21 51302 1095 5 = true := by decide +kernel

private theorem partBoth1095k21_21_0 : entry policyBoth1095k21 21 21 254000 162729 2 1 = true := by decide +kernel

private theorem partBoth1095k21_21_1 : entry policyBoth1095k21 21 21 162729 115883 3 1 = true := by decide +kernel

private theorem partBoth1095k21_21_2 : entry policyBoth1095k21 21 21 115883 86052 4 1 = true := by decide +kernel

private theorem partBoth1095k21_21_3 : entry policyBoth1095k21 21 21 86052 66748 4 999 = true := by decide +kernel

private theorem partBoth1095k21_21_4 : entry policyBoth1095k21 21 21 66748 51122 5 999 = true := by decide +kernel

private theorem partBoth1095k21_21_5 : entry policyBoth1095k21 21 21 51122 41833 5 999 = true := by decide +kernel

private theorem partBoth1095k21_21_6 : entry policyBoth1095k21 21 21 41833 35992 5 999 = true := by decide +kernel

private theorem partBoth1095k21_21_7 : entry policyBoth1095k21 21 21 35992 29158 4 0 = true := by decide +kernel

private theorem partBoth1095k21_21_8 : entry policyBoth1095k21 21 21 29158 15243 4 0 = true := by decide +kernel

private theorem partBoth1095k21_21_9 : entry policyBoth1095k21 21 21 15243 5786 2 0 = true := by decide +kernel

private theorem partBoth1095k21_21_10 : entry policyBoth1095k21 21 21 5786 3902 1 1 = true := by decide +kernel

private theorem partBoth1095k21_21_11 : entry policyBoth1095k21 21 21 3902 0 1 1 = true := by decide +kernel

theorem cBoth1095k21_21 : Covers policyBoth1095k21 21 21 :=
  ChainAt.cons partBoth1095k21_21_0 (ChainAt.cons partBoth1095k21_21_1 (ChainAt.cons partBoth1095k21_21_2 (ChainAt.cons partBoth1095k21_21_3 (ChainAt.cons partBoth1095k21_21_4 (ChainAt.cons partBoth1095k21_21_5 (ChainAt.cons partBoth1095k21_21_6 (ChainAt.cons partBoth1095k21_21_7 (ChainAt.cons partBoth1095k21_21_8 (ChainAt.cons partBoth1095k21_21_9 (ChainAt.cons partBoth1095k21_21_10 (ChainAt.endAt partBoth1095k21_21_11)))))))))))

theorem tableBoth1095k21 : Table policyBoth1095k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1095k21_21⟩

end Conjectures.Erdos272.ShortBound.HitCheck

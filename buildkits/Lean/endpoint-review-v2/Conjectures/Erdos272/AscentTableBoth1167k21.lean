module

public import Conjectures.Erdos272.AscentChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1167 through 1199 with witness sizes from 21 to 21. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.Ascent

def policyBoth1167k21 : Mid.Policy := ⟨1167, 1199, 7, 5, 8916, 95654, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1167k21 : WorstPoint.checkGains 21 51504 1167 33 = true := by decide +kernel

private theorem partBoth1167k21_21_0 : entry policyBoth1167k21 21 21 254000 149151 2 1 = true := by decide +kernel

private theorem partBoth1167k21_21_1 : entry policyBoth1167k21 21 21 149151 107205 3 1 = true := by decide +kernel

private theorem partBoth1167k21_21_2 : entry policyBoth1167k21 21 21 107205 73643 4 1 = true := by decide +kernel

private theorem partBoth1167k21_21_3 : entry policyBoth1167k21 21 21 73643 59476 4 1 = true := by decide +kernel

private theorem partBoth1167k21_21_4 : entry policyBoth1167k21 21 21 59476 49208 5 1 = true := by decide +kernel

private theorem partBoth1167k21_21_5 : entry policyBoth1167k21 21 21 49208 42781 5 1 = true := by decide +kernel

private theorem partBoth1167k21_21_6 : entry policyBoth1167k21 21 21 42781 38415 5 1 = true := by decide +kernel

private theorem partBoth1167k21_21_7 : entry policyBoth1167k21 21 21 38415 35385 5 1 = true := by decide +kernel

private theorem partBoth1167k21_21_8 : entry policyBoth1167k21 21 21 35385 33315 5 1 = true := by decide +kernel

private theorem partBoth1167k21_21_9 : entry policyBoth1167k21 21 21 33315 31173 5 0 = true := by decide +kernel

private theorem partBoth1167k21_21_10 : entry policyBoth1167k21 21 21 31173 26810 5 0 = true := by decide +kernel

private theorem partBoth1167k21_21_11 : entry policyBoth1167k21 21 21 26810 18637 4 0 = true := by decide +kernel

private theorem partBoth1167k21_21_12 : entry policyBoth1167k21 21 21 18637 4703 3 0 = true := by decide +kernel

private theorem partBoth1167k21_21_13 : entry policyBoth1167k21 21 21 4703 473 1 1 = true := by decide +kernel

private theorem partBoth1167k21_21_14 : entry policyBoth1167k21 21 21 473 0 1 1 = true := by decide +kernel

theorem cBoth1167k21_21 : Covers policyBoth1167k21 21 21 :=
  ChainAt.cons partBoth1167k21_21_0 (ChainAt.cons partBoth1167k21_21_1 (ChainAt.cons partBoth1167k21_21_2 (ChainAt.cons partBoth1167k21_21_3 (ChainAt.cons partBoth1167k21_21_4 (ChainAt.cons partBoth1167k21_21_5 (ChainAt.cons partBoth1167k21_21_6 (ChainAt.cons partBoth1167k21_21_7 (ChainAt.cons partBoth1167k21_21_8 (ChainAt.cons partBoth1167k21_21_9 (ChainAt.cons partBoth1167k21_21_10 (ChainAt.cons partBoth1167k21_21_11 (ChainAt.cons partBoth1167k21_21_12 (ChainAt.cons partBoth1167k21_21_13 (ChainAt.endAt partBoth1167k21_21_14))))))))))))))

theorem tableBoth1167k21 : Table policyBoth1167k21 21 21 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1167k21_21⟩

end Conjectures.Erdos272.ShortBound.Ascent

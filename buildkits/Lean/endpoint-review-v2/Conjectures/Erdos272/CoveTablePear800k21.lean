module

public import Conjectures.Erdos272.CoveChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 800 through 849 with witness sizes from 21 to 22. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.CoveCheck

def policyPear800k21 : Mid.Policy := ⟨800, 849, 8, 5, 9147, 83500, true⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

private theorem partPear800k21_21_0 : entry policyPear800k21 21 22 254000 124000 1 1 = true := by decide +kernel

private theorem partPear800k21_21_1 : entry policyPear800k21 21 22 124000 83573 2 1 = true := by decide +kernel

private theorem partPear800k21_21_2 : entry policyPear800k21 21 22 83573 64020 2 998 = true := by decide +kernel

private theorem partPear800k21_21_3 : entry policyPear800k21 21 22 64020 44539 3 998 = true := by decide +kernel

private theorem partPear800k21_21_4 : entry policyPear800k21 21 22 44539 32678 4 998 = true := by decide +kernel

private theorem partPear800k21_21_5 : entry policyPear800k21 21 22 32678 26281 4 998 = true := by decide +kernel

private theorem partPear800k21_21_6 : entry policyPear800k21 21 22 26281 21637 4 998 = true := by decide +kernel

private theorem partPear800k21_21_7 : entry policyPear800k21 21 22 21637 18497 4 998 = true := by decide +kernel

private theorem partPear800k21_21_8 : entry policyPear800k21 21 22 18497 14580 5 998 = true := by decide +kernel

private theorem partPear800k21_21_9 : entry policyPear800k21 21 22 14580 10164 5 998 = true := by decide +kernel

private theorem partPear800k21_21_10 : entry policyPear800k21 21 22 10164 5506 4 0 = true := by decide +kernel

private theorem partPear800k21_21_11 : entry policyPear800k21 21 22 5506 0 2 0 = true := by decide +kernel

theorem cPear800k21_21 : Covers policyPear800k21 21 22 :=
  ChainAt.cons partPear800k21_21_0 (ChainAt.cons partPear800k21_21_1 (ChainAt.cons partPear800k21_21_2 (ChainAt.cons partPear800k21_21_3 (ChainAt.cons partPear800k21_21_4 (ChainAt.cons partPear800k21_21_5 (ChainAt.cons partPear800k21_21_6 (ChainAt.cons partPear800k21_21_7 (ChainAt.cons partPear800k21_21_8 (ChainAt.cons partPear800k21_21_9 (ChainAt.cons partPear800k21_21_10 (ChainAt.endAt partPear800k21_21_11)))))))))))

theorem tablePear800k21 : Table policyPear800k21 21 22 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cPear800k21_21⟩

end Conjectures.Erdos272.ShortBound.CoveCheck

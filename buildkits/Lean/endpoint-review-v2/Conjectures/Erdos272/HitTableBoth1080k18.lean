module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1080 through 1099 with witness sizes from 18 to 18. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1080k18 : Mid.Policy := ⟨1080, 1099, 8, 5, 5894, 94615, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1080k18 : WorstPoint.checkGains 18 43072 1080 20 = true := by decide +kernel

private theorem partBoth1080k18_18_0 : entry policyBoth1080k18 18 18 254000 198904 1 1 = true := by decide +kernel

private theorem partBoth1080k18_18_1 : entry policyBoth1080k18 18 18 198904 119475 2 1 = true := by decide +kernel

private theorem partBoth1080k18_18_2 : entry policyBoth1080k18 18 18 119475 84717 3 1 = true := by decide +kernel

private theorem partBoth1080k18_18_3 : entry policyBoth1080k18 18 18 84717 62045 3 999 = true := by decide +kernel

private theorem partBoth1080k18_18_4 : entry policyBoth1080k18 18 18 62045 42990 4 999 = true := by decide +kernel

private theorem partBoth1080k18_18_5 : entry policyBoth1080k18 18 18 42990 30407 4 999 = true := by decide +kernel

private theorem partBoth1080k18_18_6 : entry policyBoth1080k18 18 18 30407 21588 4 999 = true := by decide +kernel

private theorem partBoth1080k18_18_7 : entry policyBoth1080k18 18 18 21588 9042 5 999 = true := by decide +kernel

private theorem partBoth1080k18_18_8 : entry policyBoth1080k18 18 18 9042 0 2 0 = true := by decide +kernel

theorem cBoth1080k18_18 : Covers policyBoth1080k18 18 18 :=
  ChainAt.cons partBoth1080k18_18_0 (ChainAt.cons partBoth1080k18_18_1 (ChainAt.cons partBoth1080k18_18_2 (ChainAt.cons partBoth1080k18_18_3 (ChainAt.cons partBoth1080k18_18_4 (ChainAt.cons partBoth1080k18_18_5 (ChainAt.cons partBoth1080k18_18_6 (ChainAt.cons partBoth1080k18_18_7 (ChainAt.endAt partBoth1080k18_18_8))))))))

theorem tableBoth1080k18 : Table policyBoth1080k18 18 18 := by
  intro h hh hm
  exact ⟨_,_,by omega,by omega,cBoth1080k18_18⟩

end Conjectures.Erdos272.ShortBound.HitCheck

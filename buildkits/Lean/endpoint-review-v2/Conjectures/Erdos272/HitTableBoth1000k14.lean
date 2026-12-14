module

public import Conjectures.Erdos272.HitChain
public import Conjectures.Erdos272.ReduceRegular24

/-! Integer inequalities for 1000 through 1099 with witness sizes from 14 to 15. -/

@[expose] public section
namespace Conjectures.Erdos272.ShortBound.HitCheck

def policyBoth1000k14 : Mid.Policy := ⟨1000, 1099, 8, 5, 5974, 92284, false⟩

set_option maxRecDepth 36000
set_option maxHeartbeats 36000000

theorem gainBoth1000k14 : WorstPoint.checkGains 14 32826 1000 100 = true := by decide +kernel

theorem cBoth1000k14_14 : Covers policyBoth1000k14 14 14 := by
  refine ⟨[(98716,1,1),
    (61935,2,999),
    (47899,2,999),
    (32264,3,999),
    (19801,3,999),
    (7566,3,999),
    (0,3,999)],?_⟩
  decide +kernel

private theorem partBoth1000k14_15_0 : entry policyBoth1000k14 15 15 254000 127716 1 1 = true := by decide +kernel

private theorem partBoth1000k14_15_1 : entry policyBoth1000k14 15 15 127716 98290 2 1 = true := by decide +kernel

private theorem partBoth1000k14_15_2 : entry policyBoth1000k14 15 15 98290 72004 2 999 = true := by decide +kernel

private theorem partBoth1000k14_15_3 : entry policyBoth1000k14 15 15 72004 52393 3 999 = true := by decide +kernel

private theorem partBoth1000k14_15_4 : entry policyBoth1000k14 15 15 52393 40348 3 999 = true := by decide +kernel

private theorem partBoth1000k14_15_5 : entry policyBoth1000k14 15 15 40348 31657 3 999 = true := by decide +kernel

private theorem partBoth1000k14_15_6 : entry policyBoth1000k14 15 15 31657 25343 3 999 = true := by decide +kernel

private theorem partBoth1000k14_15_7 : entry policyBoth1000k14 15 15 25343 16423 4 999 = true := by decide +kernel

private theorem partBoth1000k14_15_8 : entry policyBoth1000k14 15 15 16423 3841 4 999 = true := by decide +kernel

private theorem partBoth1000k14_15_9 : entry policyBoth1000k14 15 15 3841 0 2 0 = true := by decide +kernel

theorem cBoth1000k14_15 : Covers policyBoth1000k14 15 15 :=
  ChainAt.cons partBoth1000k14_15_0 (ChainAt.cons partBoth1000k14_15_1 (ChainAt.cons partBoth1000k14_15_2 (ChainAt.cons partBoth1000k14_15_3 (ChainAt.cons partBoth1000k14_15_4 (ChainAt.cons partBoth1000k14_15_5 (ChainAt.cons partBoth1000k14_15_6 (ChainAt.cons partBoth1000k14_15_7 (ChainAt.cons partBoth1000k14_15_8 (ChainAt.endAt partBoth1000k14_15_9)))))))))

theorem tableBoth1000k14 : Table policyBoth1000k14 14 15 := by
  intro h hh hm
  by_cases h14 : h ≤ 14
  · exact ⟨_,_,by omega,h14,cBoth1000k14_14⟩
  exact ⟨_,_,by omega,by omega,cBoth1000k14_15⟩

end Conjectures.Erdos272.ShortBound.HitCheck
